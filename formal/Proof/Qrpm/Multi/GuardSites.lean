module

public import Proof.Qrpm.Parallel.Guards

@[expose] public section

/-!
# Guards with explicitly supplied sites

The scalar book `Book.G₁`, `Book.G₂` fixes one user's sites and cuts its history at `2^38` cells
(`Book.cutH`). The joint book excludes the sites of **all** users and the whole common saved
history, so the guards take the excluded sets as arguments:

* `cutSaved`: the saved-history cutoff at `2^87` cells, the identity on every fitting history
  (`cutSaved_of_le`), of cardinality at most `2^87` (`card_cutSaved_le`), and equal to the cells of
  a saved page of at most `2^87` calls (`cutSaved_initialHist`).
* `rateGuard rates`, `capGuard rates caps`: the sampled rate is fresh and not in `rates`; the
  capacity is fresh and not in `caps`, and the rate is not in `rates`.
* `misses_sites`: the guard price depends only on the cardinalities of the sites,
  `(G + 2^76 + K) 4 2^k ≤ 2^512` (`KeepTriple.bad_k'S_at`, `KeepTriple.bad_hS_at`), where `G` bounds
  the actual grade and `2^76` is the selected user's frozen allowance.
* `sites_fit`, `misses_global`: at grade `≤ 2^156` and at most `2^105` sites per set,
  `2^156 + 2^76 + 2^105 ≤ 2^157`, so the guards miss at most `2^-352 = guardFee` per read.
* `zero_read`, `matrix_zero_of_empty`: zero states stay zero under a read; a state supported on the
  empty set is zero.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Guards

open leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave StaticWave.Cut
  GraphSigner QuantumBridge Security _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Live Trial Book
open scoped ENNReal

set_option exponentiation.threshold 600

/-! ## The saved-history cutoff -/

/-- **The saved-history cutoff**: an overfull field (more than `2^87` cells) is dropped. -/
noncomputable def cutSaved {α : Type} (A : Finset α) : Finset α :=
  if A.card ≤ 2^87 then A else ∅

theorem cutSaved_of_le {α : Type} {A : Finset α} (h : A.card ≤ 2^87) : cutSaved A = A :=
  ite_eq_left h

theorem card_cutSaved_le {α : Type} (A : Finset α) : (cutSaved A).card ≤ 2^87 := by
  unfold cutSaved
  split_ifs with h
  · exact h
  · simp

/-- **A saved page of at most `2^87` calls is never cut.** -/
theorem cutSaved_initialHist (π : Equiv.Perm (X × Z)) {L : List Trial.Call}
    (h : L.length ≤ 2^87) :
    cutSaved (initialHist π L).1 = (Trial.pageReg π L).2.2 ∧
      cutSaved (initialHist π L).2 = (Trial.pageReg π L).1 :=
  ⟨cutSaved_of_le ((card_initialHist π L).1.trans h),
    cutSaved_of_le ((card_initialHist π L).2.trans h)⟩

variable {S M : Type} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]

/-! ## Zero states -/

/-- A zero state stays zero under a read. -/
theorem zero_read (m₀ : Finset S × M) {A : QReg} (c : HwRead X Z (Finset S × M)) (r : c.Result)
    {σ : SubState (A × Live.State X Z S M)} (hσ : σ.matrix = 0) :
    (qpost m₀ c σ r).matrix = 0 := by
  show (((runtimeR (X := X) (Z := Z) m₀).queryStep (rport c) A (rsplit c A)).post σ r).matrix = 0
  erw [DSubInstrument.matrix_post, hσ, map_zero]

/-- A state supported on the empty set is zero. -/
theorem matrix_zero_of_empty {B : QReg} {σ : SubState (B × Live.State X Z S M)}
    {G : Set (Live.State X Z S M)} (hG : G = ∅) (hσ : QuerySupportedOn Prod.snd G σ.matrix) :
    σ.matrix = 0 := by
  ext i j
  by_contra hne
  have := (hσ i j hne).1
  rw [hG] at this
  exact this

/-! ## The guards at supplied sites -/

section sites

variable (π : Equiv.Perm (X × Z)) (rates : Finset X) (caps : Finset Z)

/-- **The rate guard**: the sampled rate is fresh and off the supplied rate sites. -/
def rateGuard (s : X × Z) (r₁ : Option Z × (Finset S × M)) : Set (Live.State X Z S M) :=
  missK rates (wv π s r₁).1

/-- **The capacity guard**: the capacity is fresh and off the supplied capacity sites, and the
call's rate is off the rate sites. -/
def capGuard (s : X × Z) (r₁ r₂ : Option Z × (Finset S × M)) : Set (Live.State X Z S M) :=
  {a | a ∈ missH caps (cv π s r₁ r₂) ∧ (wv π s r₁).1 ∉ rates}

end sites

variable (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word) (T : Table)
  (y : @Round p.params → X) (f : JointKey)

/-- **The guard price depends on the cardinalities, not on the origin of the sites**: with at most
`K` sites per set, actual grade at most `G` and `(G + 2^76 + K) 4 2^k ≤ 2^512`, both guards miss at
most `2^-k` per read. -/
theorem misses_sites {H : Type} (rates : H → Finset X) (caps : H → Finset Z) (G K k : ℕ)
    (hr : ∀ h, (rates h).card ≤ K) (hc : ∀ h, (caps h).card ≤ K)
    (hk : (G + 2^76 + K) * 4 * 2^k ≤ 2^512) (m₀ : Finset S × M)
    {A : QReg} (inp : Base → GraphSigner.Input) (ht : Thin π) {Tg : ℕ} (hTg : Tg ≤ G)
    (bs : List Base) :
    Trial.Misses (A := A) m₀ π (fun h ↦ rateGuard π (rates h))
      (fun h ↦ capGuard π (rates h) (caps h)) inp p (material p P T) y f
      Tg bs ((2 : ℝ≥0∞)^k)⁻¹ ((2 : ℝ≥0∞)^k)⁻¹ := by
  have hk' : (G + 2^76 + K) * 2^k ≤ 2^512 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by norm_num))) hk
  refine ⟨fun h b _ σ hσ hg ↦ ?_, fun h b _ r₁ σ hσ hg ↦ ?_⟩
  · exact bad_k'S_at m₀ π (rates h) p (material p P T) y f G K k hk
      (hr h) ht (inState (inp b)) (inState_snd _) hσ hg hTg
  · by_cases hx : (wv π (inState (inp b)) r₁).1 ∈ rates h
    · have e₁ : rateGuard (S := S) (M := M) π (rates h) (inState (inp b)) r₁ = ∅ := by
        ext a
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ha
        simp only [rateGuard, missK, Set.mem_ofPred_eq] at ha
        exact ha.2 hx
      have h0 := matrix_zero_of_empty e₁ hσ
      have hq (r₂ : Option Z × (Finset S × M)) :
          (qK' m₀ (wv π (inState (inp b)) r₁).1 σ r₂).matrix = 0 :=
        zero_read m₀ (liftRead (.readK' (wv π (inState (inp b)) r₁).1 keepR)) r₂ h0
      simp only [hq, diagMass_zero, tsum_zero]
      exact zero_le
    · have e₂ : ∀ r₂ : Option Z × (Finset S × M),
          capGuard π (rates h) (caps h) (inState (inp b)) r₁ r₂ =
            missH (caps h) (cv π (inState (inp b)) r₁ r₂) := fun r₂ ↦ by
        ext a
        simp only [capGuard, Set.mem_ofPred_eq, and_iff_left hx]
      simp only [e₂]
      exact bad_hS_at m₀ π (caps h) p (material p P T) y f G K k hk'
        (hc h) (inState (inp b)) r₁ (hσ.imp fun _ ht ↦ ht.1) hg hTg

/-- **The global sites fit**: grade `2^156`, the selected frozen allowance `2^76` and `2^105`
sites give `(2^156 + 2^76 + 2^105) 4 2^352 ≤ 2^512`. -/
theorem sites_fit : (2^156 + 2^76 + 2^105) * 4 * 2^352 ≤ 2^512 :=
  Room.fits (j := 159) (by norm_num) (by norm_num)

/-- **The global guards miss at most `2^-352` per read**, at grade `≤ 2^156` and at most `2^105`
sites per set. -/
theorem misses_global {H : Type} (rates : H → Finset X) (caps : H → Finset Z)
    (hr : ∀ h, (rates h).card ≤ 2^105) (hc : ∀ h, (caps h).card ≤ 2^105) (m₀ : Finset S × M)
    {A : QReg} (inp : Base → GraphSigner.Input) (ht : Thin π) {Tg : ℕ} (hTg : Tg ≤ 2^156)
    (bs : List Base) :
    Trial.Misses (A := A) m₀ π (fun h ↦ rateGuard π (rates h))
      (fun h ↦ capGuard π (rates h) (caps h)) inp p (material p P T) y f
      Tg bs Parallel.Qrpm.guardFee Parallel.Qrpm.guardFee :=
  misses_sites π p P T y f rates caps (2^156) (2^105) 352 hr hc sites_fit m₀ inp ht hTg bs

end leanSphincs.QuantumGame.Multi.Qrpm.Guards
