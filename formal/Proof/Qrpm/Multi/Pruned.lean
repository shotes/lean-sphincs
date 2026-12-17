module

public import Proof.Qrpm.Multi.Scan
public import Proof.Qrpm.Multi.LiveSigner
public import Proof.Qrpm.Multi.Factor
public import Proof.Qrpm.Multi.Simulate
public import Proof.Quantum.Multi.Inline

@[expose] public section

/-!
# The pruned multi-user QRPM game and the physical cut at `6 P q` slots

At a global value `w` of the private tables, round outputs and shared keys, the eager game of the
simulated serial expansion of a multi-user parallel adversary is the keyed play on the joint
machine (`law_factorₙ`). The pruned game projects, at the first request of each key `(i, m)`, onto
the keyed clear window of the digest labels of user `i` (`clearAt`); repeats and failed scans run
the actual signer without a second cut. With `q` layers of width `P` (`W = P q` slots, `6 W`
scalar sponge calls), at most `t = min B (n * 2^27)` signing attempts in total and
`S = (6 G W + G Kp + 38 t) L u`, `G = 1024` (`liveCredit`), on the joint load certificate
`CutGood`:

* `pruned_at_live`, `compressed_pruned`: `√compressed ≤ √prunedAtₙ + √S`;
* `contact_at_live`: for any terminal contact set `J`,
  `√(prunedContact J) ≤ √(uncutContact J) + √S`.

Over any finite common world `θ ↦ (A, T, y, π, f)` the injectivity flag of the public words stays
outside the games and the certificate is paid once by its failure probability:

* `scan_world`: `√E[1_inj compressed] ≤ √E[1_inj pruned] + √S + √E[bad]`;
* `contact_world`: `√E[1_{inj ∧ good} prunedContact] ≤ √E[1_inj uncutContact] + √S`;
* `cut_world`, `cut_total` (tables, words, rounds, permutation, keys; `E_cut = cutCost p n`): if on
  good samples the pruned game is at most a sector payoff plus its contact residual, then
  `√E[1_inj compressed] ≤ √E[1_inj sec] + √E[1_inj uncutContact] + 2 √S + √E_cut`.

The square roots are taken once; there is no factor of `n` or `t` in the live part `6 G W L u`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Load _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open IPFunctor Spec Private QuantumBridge Stopped StaticWave StaticWave.GraphSigner
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key load)
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  {n P : ℕ} (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M) (m₀ : Fin n → M)
  (b : Multi.Adversary n P Parallel.Rpm)

/-- **The keyed clear window of the joint store**: no label of key `(i, m)` incident to the live
databases or the hardwire, or self-aliased, in user `i`'s window of `L` bases. -/
noncomputable def clearAt (B : QReg) : Key n → Word → Set (B × @Storeₙ p.params M n) :=
  letI := p.params
  clearKey (cutP A) (cutRoot p (ys w)) (keys (fs w)).1 (keys (fs w)).2 π (limit p) B
    (JMem n (Coord n) M)

/-- **The pruned game** at the global value `w`. Memoization is by user and message. -/
noncomputable def prunedAtₙ : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  Keyed.pruned id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w) Multi.Shared.Won
    (clearAt π p A w) (userAt π p A w b) (fun _ ↦ none) (entryAt π p A w m₀)

/-- **The eager (compressed) game** at the global value `w`, averaged over the private words of
all keys. -/
noncomputable def compressedAtₙ : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  avg fun R : Fin n → Bases ↦
    (oracleₙ p m₀).evalDist₂ .instruments (realizeT w (programmedₙ π p A R us b))
      (SubState.basis ()) Multi.Shared.Won

/-- The keyed contact residual of the joint game for the clear family `G` and the contact set `J`,
weighed after the judge. -/
noncomputable def contactAtₙ (J : Set (@Storeₙ p.params M n))
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n)) : ℝ≥0∞ :=
  letI := p.params
  keyedResidual id (∅, m₀) w (issueAt π p A w us) (judgeₙ π p A w) J G (userAt π p A w b)
    (fun _ ↦ none) (entryAt π p A w m₀)

variable {π p A w us m₀ b}

section charges

variable {q B : ℕ} (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit)
include hb

/-- The tagged expansion makes `6 P q` direct calls on every path. -/
theorem userAt_direct :
    IFreeM.IsChargeBound (userAt π p A w b) (Multi.charge Multi.direct) (6 * (P * q)) := by
  let _ := p.params
  exact Multi.charge_logSigns _ [] ((taggedBounded_simSerial π hb) _).1

/-- The tagged expansion makes at most `t = min B (n * 2^27)` signing requests on every path. -/
theorem userAt_signing :
    IFreeM.IsChargeBound (userAt π p A w b) (Multi.charge Multi.signing) (attempts p n B) := by
  let _ := p.params
  exact Multi.charge_logSigns _ [] ((taggedBounded_simSerial π hb) _).2.1

end charges

variable {q B : ℕ}

/-- **The cut at a fixed global value**, on the joint load certificate. -/
theorem pruned_at_live (hA : Function.Injective A)
    (h : letI := p.params; CutGood p A (table w) (ys w) π (fs w))
    (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    avg (fun R : Key n → Word ↦ (Keyed.play id (oracleₙ p m₀) w (issueAt π p A w us)
      (judgeₙ π p A w) R (userAt π p A w b)).outcomeMeasure (entryAt π p A w m₀)
        Multi.Shared.Won) ^ (2⁻¹ : ℝ) ≤
      prunedAtₙ π p A w us m₀ b ^ (2⁻¹ : ℝ) + liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact live_amortized_entry id (∅, m₀) w (issueAt π p A w us) (judgeₙ π p A w)
    Multi.Shared.Won MeasurableSpace.measurableSet_top p (cutP A) (cutRoot p (ys w))
    (keys (fs w)).1 (keys (fs w)).2 π (cutH p A (table w) (ys w) π (fs w))
    (cutK p A (table w) (ys w)) (cutK' p A (table w) (ys w) π (fs w)) (cutP_length A)
    (cutRoot_length p (ys w)) (word_bytes_injective hA) h.cutReady
    (fun z u m B ↦ issue_live π p A w us u (fun _ ↦ z) m B) (userAt π p A w b)
    (userAt_direct hb) (userAt_signing hb) le_rfl (entryAt π p A w m₀)
    (entry_live (cutP A) (cutRoot p (ys w)) π p A w (∅, m₀) _)

/-- **The compressed game is at most the pruned game plus the cut**, at a fixed global value, on
the joint load certificate. -/
theorem compressed_pruned (hA : Function.Injective A)
    (h : letI := p.params; CutGood p A (table w) (ys w) π (fs w))
    (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit) :
    compressedAtₙ π p A w us m₀ b ^ (2⁻¹ : ℝ) ≤
      prunedAtₙ π p A w us m₀ b ^ (2⁻¹ : ℝ) + liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  refine le_of_eq_of_le ?_ (pruned_at_live hA h hb)
  unfold compressedAtₙ
  rw [avg_congr fun R ↦ law_factorₙ π p A w R us b m₀]
  exact congrArg (· ^ (2⁻¹ : ℝ)) (avg_equiv (Equiv.curry (Fin n) Req Word).symm
    fun R ↦ (Keyed.play id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w) R
      (userAt π p A w b)).outcomeMeasure (entryAt π p A w m₀) Multi.Shared.Won)

/-- **The contact cut at a fixed global value**: the contact residual of the pruned game exceeds
the uncut contact residual by at most the same credit, on the joint load certificate. -/
theorem contact_at_live (hA : Function.Injective A)
    (h : letI := p.params; CutGood p A (table w) (ys w) π (fs w))
    (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit) (J : Set (@Storeₙ p.params M n)) :
    contactAtₙ π p A w us m₀ b J (clearAt π p A w) ^ (2⁻¹ : ℝ) ≤
      contactAtₙ π p A w us m₀ b J (fun _ _ _ ↦ Set.univ) ^ (2⁻¹ : ℝ) +
        liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  exact contact_cut_entry id (∅, m₀) w (issueAt π p A w us) (judgeₙ π p A w) J p (cutP A)
    (cutRoot p (ys w)) (keys (fs w)).1 (keys (fs w)).2 π (cutH p A (table w) (ys w) π (fs w))
    (cutK p A (table w) (ys w)) (cutK' p A (table w) (ys w) π (fs w)) (cutP_length A)
    (cutRoot_length p (ys w)) (word_bytes_injective hA) h.cutReady
    (fun z u m B ↦ issue_live π p A w us u (fun _ ↦ z) m B) (userAt π p A w b)
    (userAt_direct hb) (userAt_signing hb) le_rfl (entryAt π p A w m₀)
    (entry_live (cutP A) (cutRoot p (ys w)) π p A w (∅, m₀) _)

/-- The compressed game is a probability. -/
theorem compressedAtₙ_le_one : compressedAtₙ π p A w us m₀ b ≤ 1 := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact avg_le fun R ↦ (MeasureTheory.measure_mono (Set.subset_univ _)).trans
    (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

/-! ## Over the common world -/

variable (π p us m₀ b)

/-- The users' global value from their tables, round outputs and shared keys. -/
noncomputable abbrev worldOf (T : Fin n → Table) (y : Fin n → @Round p.params → X)
    (f : JointKey) : @World p.params n :=
  letI := p.params
  assign T y f

theorem cutGood_world {T : Fin n → Table} {y : Fin n → @Round p.params → X} {f : JointKey}
    (h : CutGood p A T y π f) :
    letI := p.params
    CutGood p A (table (worldOf p T y f)) (ys (worldOf p T y f)) π (fs (worldOf p T y f)) := by
  let _ := p.params
  rwa [table_assign, ys_assign, fs_assign]

section world

variable {Θ : Type} [Fintype Θ] [Nonempty Θ] (Aθ : Θ → Fin n → Word) (Tθ : Θ → Fin n → Table)
  (yθ : Θ → Fin n → @Round p.params → X) (πθ : Θ → Equiv.Perm (X × Z)) (fθ : Θ → JointKey)

/-- The global value of a sample of the common world. -/
noncomputable abbrev wθ (θ : Θ) : @World p.params n := worldOf p (Tθ θ) (yθ θ) (fθ θ)

/-- The failure of the joint load certificate at injective public words. -/
noncomputable abbrev badθ (θ : Θ) : ℝ≥0∞ :=
  flag (Function.Injective (Aθ θ) ∧ ¬CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ))

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by
  unfold flag
  split_ifs <;> simp

/-- **The forward cut over any common world.** The injectivity flag of the public words stays
outside the games; the joint load certificate is paid once by its failure probability:

`√E[1_inj · compressed] ≤ √E[1_inj · pruned] + √((6 G W + G Kp + 38 t) L u) + √E[bad]`. -/
theorem scan_world (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit) :
    (avg fun θ ↦ flag (Function.Injective (Aθ θ)) *
      compressedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b) ^ (2⁻¹ : ℝ) ≤
      (avg fun θ ↦ flag (Function.Injective (Aθ θ)) *
        prunedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b) ^ (2⁻¹ : ℝ) +
        liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) + (avg (badθ p Aθ Tθ yθ πθ fθ)) ^ (2⁻¹ : ℝ) := by
  have H := root_ready (fun θ ↦ flag (Function.Injective (Aθ θ)) *
      compressedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b)
    (fun θ ↦ flag (Function.Injective (Aθ θ)) *
      prunedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b)
    (fun θ ↦ Function.Injective (Aθ θ) →
      CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ)) (liveCredit p n B (P * q))
    (fun θ ↦ mul_le_one' (flag_le_one _) compressedAtₙ_le_one) fun θ hg ↦ by
      by_cases hA : Function.Injective (Aθ θ)
      · have h1 : flag (Function.Injective (Aθ θ)) = 1 := ite_eq_left hA
        rw [h1, one_mul, one_mul]
        exact compressed_pruned hA (cutGood_world (πθ θ) p (hg hA)) hb
      · have h0 : flag (Function.Injective (Aθ θ)) = 0 := ite_eq_right hA
        rw [h0, zero_mul, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        exact zero_le
  refine H.trans (add_le_add le_rfl (le_of_eq (congrArg (· ^ (2⁻¹ : ℝ))
    (avg_congr fun θ ↦ congrArg flag (propext not_imp)))))

/-- **The contact cut over any common world.** The readiness indicator (injective public words
and the joint load certificate) is inserted before averaging and weakened to the injectivity flag
on the uncut contact. -/
theorem contact_world (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit)
    (J : Θ → Set (@Storeₙ p.params M n)) :
    (avg fun θ ↦ flag (Function.Injective (Aθ θ) ∧
        CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ)) *
      contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ)
        (clearAt (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ))) ^ (2⁻¹ : ℝ) ≤
      (avg fun θ ↦ flag (Function.Injective (Aθ θ)) *
        contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ) (fun _ _ _ ↦ Set.univ))
        ^ (2⁻¹ : ℝ) + liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) :=
  root_ready_part
    (fun θ ↦ contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ)
      (clearAt (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ)))
    (fun θ ↦ flag (Function.Injective (Aθ θ)) *
      contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ) (fun _ _ _ ↦ Set.univ))
    (fun θ ↦ Function.Injective (Aθ θ) ∧ CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ))
    (liveCredit p n B (P * q)) fun θ hg ↦ by
    have h1 : flag (Function.Injective (Aθ θ)) = 1 := ite_eq_left hg.1
    rw [h1, one_mul]
    exact contact_at_live hg.1 (cutGood_world (πθ θ) p hg.2) hb _

/-- **The total cut over any common world**: both comparisons and one failure cost. If on every
injective sample with the joint load certificate the pruned game is at most a sector payoff `sec`
plus the contact residual of the pruned game, then

`√E[1_inj · compressed] ≤ √E[1_inj · sec] + √E[1_inj · uncutContact] + 2 √S + √E[bad]`,

`S = (6 G W + G Kp + 38 t) L u`, `W = P q`. -/
theorem cut_world (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit)
    (sec : Θ → ℝ≥0∞) (J : Θ → Set (@Storeₙ p.params M n))
    (hsplit : ∀ θ, Function.Injective (Aθ θ) → CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ) →
      prunedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b ≤ sec θ +
        contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ)
          (clearAt (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ))) :
    (avg fun θ ↦ flag (Function.Injective (Aθ θ)) *
      compressedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b) ^ (2⁻¹ : ℝ) ≤
      (avg fun θ ↦ flag (Function.Injective (Aθ θ)) * sec θ) ^ (2⁻¹ : ℝ) +
      (avg fun θ ↦ flag (Function.Injective (Aθ θ)) *
        contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ) (fun _ _ _ ↦ Set.univ))
        ^ (2⁻¹ : ℝ) +
      2 * liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) + (avg (badθ p Aθ Tθ yθ πθ fθ)) ^ (2⁻¹ : ℝ) := by
  refine root_total (fun θ ↦ flag (Function.Injective (Aθ θ)) *
      compressedAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b)
    (fun θ ↦ flag (Function.Injective (Aθ θ)) * sec θ)
    (fun θ ↦ flag (Function.Injective (Aθ θ)) *
      contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ) (fun _ _ _ ↦ Set.univ))
    (badθ p Aθ Tθ yθ πθ fθ) (liveCredit p n B (P * q)) fun θ ↦ ?_
  have hz : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  by_cases hA : Function.Injective (Aθ θ)
  · have h1 : flag (Function.Injective (Aθ θ)) = 1 := ite_eq_left hA
    rw [h1, one_mul, one_mul, one_mul]
    by_cases hg : CutGood p (Aθ θ) (Tθ θ) (yθ θ) (πθ θ) (fθ θ)
    · have hc := compressed_pruned (us := us) (m₀ := m₀) hA (cutGood_world (πθ θ) p hg) hb
      have hs := Compare.root_mono (hsplit θ hA hg)
      have hr := ENNReal.rpow_add_le_add_rpow (sec θ)
        (contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ)
          (clearAt (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ))) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2⁻¹ : ℝ) ≤ 1)
      have hk := contact_at_live (us := us) (m₀ := m₀) hA (cutGood_world (πθ θ) p hg) hb (J θ)
      calc _ ≤ _ := hc
        _ ≤ _ := add_le_add (hs.trans hr) le_rfl
        _ ≤ _ := add_le_add (add_le_add le_rfl hk) le_rfl
        _ = sec θ ^ (2⁻¹ : ℝ) + contactAtₙ (πθ θ) p (Aθ θ) (wθ p Tθ yθ fθ θ) us m₀ b (J θ)
              (fun _ _ _ ↦ Set.univ) ^ (2⁻¹ : ℝ) + 2 * liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) :=
            by ring
        _ ≤ _ := le_self_add
    · have hb1 : badθ p Aθ Tθ yθ πθ fθ θ = 1 := ite_eq_left ⟨hA, hg⟩
      rw [hb1, ENNReal.one_rpow]
      exact (ENNReal.rpow_le_one compressedAtₙ_le_one (by norm_num)).trans le_add_self
  · have h0 : flag (Function.Injective (Aθ θ)) = 0 := ite_eq_right hA
    rw [h0, zero_mul, hz]
    exact zero_le

end world

/-! ## The common world in the order tables, words, rounds, permutation, keys -/

section nested

/-- The failure probability of the joint load certificate is at most `E_cut`, averaged over the
tables as well. -/
theorem avg_bad_le :
    (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun f : JointKey ↦ flag (Function.Injective A ∧ ¬CutGood p A T y π f)) ≤
      cutCost p n :=
  avg_le fun T ↦ avg_not_cutGood_le p T

/-- **The total cut over the common world** in the order tables, public words, round outputs,
permutation, keys, with one failure cost `E_cut = cutCost p n`:

`√E[1_inj · compressed] ≤ √E[1_inj · sec] + √E[1_inj · uncutContact] + 2 √S + √E_cut`. -/
theorem cut_total (hb : Multi.Bounded b q (min B (n * 2^27)) p.limit)
    (sec : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → ℝ≥0∞)
    (J : (Fin n → Table) → (Fin n → Word) → (Fin n → @Round p.params → X) →
      Equiv.Perm (X × Z) → JointKey → Set (@Storeₙ p.params M n))
    (hsplit : ∀ T A y π f, Function.Injective A → CutGood p A T y π f →
      prunedAtₙ π p A (worldOf p T y f) us m₀ b ≤ sec T A y π f +
        contactAtₙ π p A (worldOf p T y f) us m₀ b (J T A y π f)
          (clearAt π p A (worldOf p T y f))) :
    (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
        avg fun f : JointKey ↦ flag (Function.Injective A) *
          compressedAtₙ π p A (worldOf p T y f) us m₀ b) ^ (2⁻¹ : ℝ) ≤
      (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) * sec T A y π f) ^ (2⁻¹ : ℝ) +
      (avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) *
            contactAtₙ π p A (worldOf p T y f) us m₀ b (J T A y π f) (fun _ _ _ ↦ Set.univ))
        ^ (2⁻¹ : ℝ) +
      2 * liveCredit p n B (P * q) ^ (2⁻¹ : ℝ) + cutCost p n ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  let i₁ : Fintype (Equiv.Perm (X × Z) × JointKey) := inferInstance
  let i₂ : Fintype ((Fin n → @Round p.params → X) × Equiv.Perm (X × Z) × JointKey) :=
    inferInstance
  let i₃ : Fintype ((Fin n → Word) × (Fin n → @Round p.params → X) × Equiv.Perm (X × Z) ×
    JointKey) := inferInstance
  let i₄ : Fintype ((Fin n → Table) × (Fin n → Word) × (Fin n → @Round p.params → X) ×
    Equiv.Perm (X × Z) × JointKey) := inferInstance
  have H := cut_world p us m₀ b
    (Θ := (Fin n → Table) × (Fin n → Word) × (Fin n → @Round p.params → X) ×
      Equiv.Perm (X × Z) × JointKey)
    (fun θ ↦ θ.2.1) (fun θ ↦ θ.1) (fun θ ↦ θ.2.2.1) (fun θ ↦ θ.2.2.2.1) (fun θ ↦ θ.2.2.2.2) hb
    (fun θ ↦ sec θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2)
    (fun θ ↦ J θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2)
    (fun θ hA hg ↦ hsplit θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 hA hg)
  simp only [avg_prod] at H
  exact H.trans (add_le_add le_rfl (Compare.root_mono (avg_bad_le p)))

end nested

end leanSphincs.QuantumGame.Multi.Qrpm

end
