module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Qrom.Assembly.Verified
public import Proof.Qrom.Multi.Collision

@[expose] public section

/-!
# The static cutoffs of all signers on one shared digest oracle

The private game of `n` keys (`privateWin`): one uniform digest table `H` serves every user, the
public fields `A u`, private tables `T u` and bases `R u` are independent per key, and the game is
a subexpectation, weighted by the flag of distinct public fields. The runtime `O H` of the direct
oracle is arbitrary.

At each key the two pointwise static cutoffs of `StaticWave.Verified` apply for the shared `H`:
the window condition `Good` and the WOTS+C condition `¬ Bad` (`GoodAll`). At tables satisfying
both at every key the capped signer *is* the detached signer, for every message
(`cappedₙ_eq_detachedₙ`), so the whole logged law is unchanged. The eight standard boundary
surrogates are announced at setup per key (`revealₙ`), and the adversary forgets them (`forgetₙ`)
with every charge preserved (`bounded_forgetₙ`, `winOf_revealₙ`).

Off `GoodAll` the win is at most `1` and some key fails; a union bound over the keys, with no
independence between the good flags, gives `private_le_verified`:
`privateWin ≤ verifiedWin + n (W + D₀)` (`staticLoss`).
-/

namespace leanSphincs.QuantumGame.Multi.Ranked

open Spec Private StaticWave StaticWave.Wots _root_.Quantum
open scoped ENNReal

variable {n : ℕ} (p : Profile)

/-! ## Per-key honest parties -/

/-- The detached honest party of every key, against the shared digest function `G`. -/
def detachedₙ (G : Hash) (A : Fin n → Word) (T : Fin n → Table) (R : Fin n → Bases) : Honest n :=
  fun u ↦ detached p G (A u) (T u) (R u)

/-- The capped honest party of every key: both static cutoffs in the signing algorithm. -/
noncomputable def cappedₙ (G : Hash) (A : Fin n → Word) (T : Fin n → Table) (R : Fin n → Bases) :
    Honest n :=
  fun u ↦ capped p G (A u) (T u) (R u)

/-- Both static conditions at every key. -/
def GoodAll (G : Hash) (A : Fin n → Word) (T : Fin n → Table) : Prop :=
  ∀ u, Good p G (A u) (T u) ∧ ¬Bad p G (A u) (T u)

/-- **Static agreement.** On good tables the capped signers are the detached signers, for every
message of every key. -/
theorem cappedₙ_eq_detachedₙ {G : Hash} (len : ∀ x, (G x).length = 32) {A : Fin n → Word}
    {T : Fin n → Table} (hg : GoodAll p G A T) (R : Fin n → Bases) :
    cappedₙ p G A T R = detachedₙ p G A T R :=
  funext fun u ↦ capped_eq_detached p (A u) (T u) (R u) len (hg u).1 (hg u).2

/-! ## The announced surrogates -/

/-- Announce the boundary surrogates of every key at setup. Verification and signing are
unchanged. -/
def revealₙ (T : Fin n → Table) (h : Honest n) : Honest n :=
  fun u ↦ Surrogates.reveal p (T u) (h u)

/-- The adversary forgets the announced surrogates of every key. -/
def forgetₙ {J : Type} {Rg : J → QReg} (b : TaggedAdversary n Rg) : TaggedAdversary n Rg :=
  fun pk ↦ b fun u ↦ (pk u).take ((pk u).length - (20 - p.b) * N)

theorem bounded_forgetₙ {P : ℕ} {I : Type} {R : I → QReg} {b : Adversary n P R} {q B s : ℕ}
    (h : Bounded b q B s) : Bounded (forgetₙ p b) q B s :=
  fun _ ↦ h _

theorem forgetₙ_revealₙ {J : Type} {Rg : J → QReg} (T : Fin n → Table) (h : Honest n)
    (b : TaggedAdversary n Rg) :
    forgetₙ p b (fun u ↦ (revealₙ p T h u).pk) = b fun u ↦ (h u).pk := by
  refine congrArg b (funext fun u ↦ ?_)
  simp only [revealₙ, Surrogates.reveal, List.length_append, Surrogates.length_flatten,
    Nat.add_sub_cancel, List.take_left]

theorem lawOf_revealₙ {J : Type} {Rg : J → QReg} (T : Fin n → Table)
    (O : QuantumRuntime (directSpec Rg)) (h : Honest n) (b : TaggedAdversary n Rg) :
    lawOf O (revealₙ p T h) (forgetₙ p b) = lawOf O h b := by
  unfold lawOf
  rw [forgetₙ_revealₙ]
  rfl

/-- **The retraction**: announcing and forgetting the surrogates is invisible. -/
theorem winOf_revealₙ {J : Type} {Rg : J → QReg} (T : Fin n → Table)
    (O : QuantumRuntime (directSpec Rg)) (h : Honest n) (b : TaggedAdversary n Rg) :
    winOf O (revealₙ p T h) (forgetₙ p b) = winOf O h b := by
  unfold winOf
  rw [lawOf_revealₙ]
  rfl

theorem winOf_le_one' {J : Type} {Rg : J → QReg} (O : QuantumRuntime (directSpec Rg))
    (h : Honest n) (b : TaggedAdversary n Rg) : winOf O h b ≤ 1 := by
  let : MeasurableSpace (Output n) := ⊤
  have hi : MeasureTheory.IsSubprobabilityMeasure (lawOf O h b) := by unfold lawOf; infer_instance
  exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans hi.1

/-! ## The private game and its static cutoff -/

variable {J : Type} {Rg : J → QReg} (A : Fin n → Word)
  (O : Qrom.Digests → QuantumRuntime (directSpec Rg)) (b : TaggedAdversary n Rg)

/-- **The private game of `n` keys on one shared digest oracle** at fixed public fields `A`. -/
noncomputable def privateWin : ℝ≥0∞ :=
  avg fun T : Fin n → Table ↦ avg fun H : Qrom.Digests ↦ avg fun R : Fin n → Bases ↦
    winOf (O H) (detachedₙ p (Qrom.publicH H) A T R) b

/-- The game with both static cutoffs at every key flagged, the surrogates announced. -/
noncomputable def verifiedWin : ℝ≥0∞ :=
  avg fun T : Fin n → Table ↦ avg fun H : Qrom.Digests ↦
    flag (GoodAll p (Qrom.publicH H) A T) * avg fun R : Fin n → Bases ↦
      winOf (O H) (revealₙ p T (cappedₙ p (Qrom.publicH H) A T R)) b

/-- The static loss of `n` keys: `n (W + D₀)`. -/
noncomputable def staticLoss (n : ℕ) : ℝ≥0∞ := n * (qromWotsLoss p + windowLoss p)

/-- The per-key failure flags. -/
noncomputable def failFlag (G : Hash) (P : Word) (T : Table) : ℝ≥0∞ :=
  flag (¬Good p G P T) + flag (Bad p G P T)

theorem one_le_sum_failFlag {G : Hash} {A : Fin n → Word} {T : Fin n → Table}
    (hg : ¬GoodAll p G A T) : 1 ≤ ∑ u, failFlag p G (A u) (T u) := by
  obtain ⟨u, hu⟩ := not_forall.mp hg
  refine le_trans ?_ (Finset.single_le_sum (f := fun u ↦ failFlag p G (A u) (T u))
    (fun _ _ ↦ zero_le) (Finset.mem_univ u))
  rcases not_and_or.mp hu with h | h
  · rw [failFlag, flag_true h]; exact le_self_add
  · rw [failFlag, flag_true (not_not.mp h)]; exact le_add_self

/-- **Pointwise static cutoff** at fixed `T, H`. -/
theorem point_le (T : Fin n → Table) (H : Qrom.Digests) :
    avg (fun R : Fin n → Bases ↦ winOf (O H) (detachedₙ p (Qrom.publicH H) A T R) b) ≤
      flag (GoodAll p (Qrom.publicH H) A T) *
        avg (fun R : Fin n → Bases ↦
          winOf (O H) (revealₙ p T (cappedₙ p (Qrom.publicH H) A T R)) (forgetₙ p b)) +
        ∑ u, failFlag p (Qrom.publicH H) (A u) (T u) := by
  by_cases hg : GoodAll p (Qrom.publicH H) A T
  · rw [flag_true hg, one_mul]
    refine le_trans (le_of_eq (avg_congr fun R ↦ ?_)) le_self_add
    rw [winOf_revealₙ, cappedₙ_eq_detachedₙ p (Qrom.publicH_length H) hg]
  · exact (avg_le fun R ↦ winOf_le_one' _ _ _).trans
      ((one_le_sum_failFlag p hg).trans le_add_self)

/-- The window failure at fixed private material, for the actual root computed from `H`. -/
theorem avg_notGood_le (P : Word) (T : Table) :
    avg (fun H : Qrom.Digests ↦ flag (¬Good p (Qrom.publicH H) P T)) ≤ windowLoss p := by
  cases p
  · let := SampleableType.ofFintype Qrom.Digests
    rw [avg_flag_eq]
    have hr := leanSphincs.Quantum.Windows.prob_miss_xor_rootOf (fun _ _ ↦ []) (P := P.toList)
      (by simp [N]) (fun H ↦ Stopped.root .standard (Qrom.publicH H) P T)
      (fun H ↦ StaticWave.length_root .standard (Qrom.publicH_length H) P T)
    refine le_trans ?_ hr.le
    refine prEvent_mono _ _ _ fun H hH hw ↦ hH ?_
    exact (windowHit_congr (keccak256_windowHashes H P T)).mpr hw
  · simp only [flag_false (not_not.mpr (good_automated _ _ _))]
    rw [avg_const]
    exact zero_le

theorem avg_failFlag_le (P : Word) (T : Table) :
    avg (fun H : Qrom.Digests ↦ failFlag p (Qrom.publicH H) P T) ≤
      qromWotsLoss p + windowLoss p := by
  simp only [failFlag]
  rw [avg_add, add_comm]
  exact add_le_add (qrom_avg_bad_le p P T) (avg_notGood_le p P T)

theorem avg_sum_failFlag :
    (avg fun T : Fin n → Table ↦ avg fun H : Qrom.Digests ↦
      ∑ u, failFlag p (Qrom.publicH H) (A u) (T u)) ≤ staticLoss p n := by
  simp only [Multi.Qrom.avg_sum_fin]
  calc _ ≤ ∑ _u : Fin n, (qromWotsLoss p + windowLoss p) := Finset.sum_le_sum fun u _ ↦
        (Multi.Qrom.avg_coord u
          (fun t ↦ avg fun H : Qrom.Digests ↦ failFlag p (Qrom.publicH H) (A u) t)).trans_le
          (avg_le fun T ↦ avg_failFlag_le p (A u) T)
    _ = staticLoss p n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, staticLoss]

/-- **The static cutoff of all signers**: `privateWin ≤ verifiedWin + n (W + D₀)`, the adversary
forgetting the announced surrogates. No independence between the keys' good flags. -/
theorem private_le_verified :
    privateWin p A O b ≤ verifiedWin p A O (forgetₙ p b) + staticLoss p n := by
  refine le_trans ?_ (add_le_add le_rfl (avg_sum_failFlag p A))
  unfold privateWin verifiedWin
  simp only [← avg_add]
  exact avg_mono fun T ↦ avg_mono fun H ↦ point_le p A O b T H

end leanSphincs.QuantumGame.Multi.Ranked

end
