module

public import Proof.Qrpm.Multi.Prepared

@[expose] public section

/-!
# The exceptional weight of the multi-user shadow

At one world `(A, Tb, π, y, f)` of the common experiment the sector split pays, besides the
sector payoff and the contact residual, the uniform weight of the triples `(h, k, k')` outside the
joint prepared world, the failure of a world-level side condition `en` (the enabled extra
layer `enabledₙ` in the assembly) and the global clean-window surcharge `G N L u` (`G = 1024`) at
`N = trialBound n` (`exceptionalₙ`).

* `le_sector_exceptional`: a three-stage bound for any static predicate `UsableAll ∧ en ∧ Ok'` (the
  conclusion of `Stages.le_avg`) is a bound by the sector payoff of `Ok'`, the exceptional weight
  and the residual.
* `avg_exceptionalₙ_le`: with the injectivity indicator of the public words kept inside, the
  exceptional weight averages to at most `preparedCost n + c + G N L u`, `c` the averaged failure
  of `en`: the scalar marginals of every user once, the joint terms once, and the surcharge once —
  never a per user copy of the joint terms.
* `exceptional_le_bookCost`: for `c = disabledCost n (singleBound n)` this is at most the ledger's
  `bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n)`, whose remaining
  summands (`n 2^-92 + E_hw`) are only added.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge Paths Spec Private
open _root_.Quantum _root_.Quantum.Sponge

variable {n : ℕ} (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (Tb : Fin n → Table)
  (y : Fin n → @Round p.params → X) (f : JointKey)

/-- **The exceptional weight of one world**: the triples outside the joint prepared world, the
failure of the world-level side condition `en`, and the clean-window surcharge of all users. -/
noncomputable def exceptionalₙ (en : Prop) : ℝ≥0∞ :=
  avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
    flag (¬UsableAll π p A Tb y f (h, k, k'))) + flag (¬en) +
    1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹

variable {π p A Tb y f}

/-- **The sector payoff, the exceptional weight and the residual.** -/
theorem le_sector_exceptional {V cr : ℝ≥0∞} {en : Prop}
    (Ok' : (X → Z) → (X → Z) → (Z → X) → Prop) (Gv : (X → Z) → (X → Z) → (Z → X) → ℝ≥0∞)
    (h : V ≤ avg (fun k ↦ avg fun k' ↦ avg fun h ↦
        flag (¬(UsableAll π p A Tb y f (h, k, k') ∧ en ∧ Ok' k k' h)) + Gv k k' h) +
      1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ + cr) :
    V ≤ avg (fun k ↦ avg fun k' ↦ avg fun h ↦ flag (¬Ok' k k' h) + Gv k k' h) +
      exceptionalₙ π p A Tb y f en + cr := by
  have h1 : avg (fun k ↦ avg fun k' ↦ avg fun h ↦
        flag (¬(UsableAll π p A Tb y f (h, k, k') ∧ en ∧ Ok' k k' h)) + Gv k k' h) ≤
      avg (fun k ↦ avg fun k' ↦ avg fun h ↦
        flag (¬UsableAll π p A Tb y f (h, k, k')) + flag (¬en) + (flag (¬Ok' k k' h) + Gv k k' h)) := by
    refine avg_mono fun k ↦ avg_mono fun k' ↦ avg_mono fun h ↦ ?_
    rw [← add_assoc]
    refine add_le_add ((flag_mono fun hn ↦ ?_).trans ((FixedTrial.flag_or_le _ _).trans
      (add_le_add (FixedTrial.flag_or_le _ _) le_rfl))) le_rfl
    exact (not_and_or.mp hn).elim (fun hu ↦ .inl (.inl hu))
      fun hr ↦ (not_and_or.mp hr).elim (fun he ↦ .inl (.inr he)) .inr
  refine h.trans ((add_le_add (add_le_add h1 le_rfl) le_rfl).trans (le_of_eq ?_))
  simp only [exceptionalₙ, avg_add, avg_const]
  ring

variable (p)

/-- **The exceptional weight averages** to at most `preparedCost n + c + G N L u` with the
injectivity indicator of the public words inside the average. -/
theorem avg_exceptionalₙ_le
    (en : (Fin n → Word) → (Fin n → Table) → Equiv.Perm (X × Z) → (Fin n → @Round p.params → X) →
      JointKey → Prop) {c : ℝ≥0∞}
    (hen : (avg fun A : Fin n → Word ↦ avg fun Tb : Fin n → Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦
        flag (Function.Injective A ∧ ¬en A Tb π y f)) ≤ c) :
    (avg fun A : Fin n → Word ↦ avg fun Tb : Fin n → Table ↦ avg fun π : Equiv.Perm (X × Z) ↦
      avg fun y : Fin n → @Round p.params → X ↦ avg fun f : JointKey ↦
        flag (Function.Injective A) * exceptionalₙ π p A Tb y f (en A Tb π y f)) ≤
      preparedCost n + c +
        1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  have e (A : Fin n → Word) (Tb : Fin n → Table) (π : Equiv.Perm (X × Z))
      (y : Fin n → @Round p.params → X) (f : JointKey) :
      flag (Function.Injective A) * exceptionalₙ π p A Tb y f (en A Tb π y f) ≤
        avg (fun k : X → Z ↦ avg fun k' : X → Z ↦ avg fun h : Z → X ↦
          flag (Function.Injective A ∧ ¬UsableAll π p A Tb y f (h, k, k'))) +
        flag (Function.Injective A ∧ ¬en A Tb π y f) +
          1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
    rw [exceptionalₙ, mul_add, mul_add]
    refine add_le_add (add_le_add (le_of_eq ?_) (le_of_eq ?_))
      (mul_le_of_le_one_left' (Load.flag_le_one _))
    · simp only [← avg_mul, FixedSplit.flag_and']
    · rw [FixedSplit.flag_and']
  refine (avg_mono fun A ↦ avg_mono fun Tb ↦ avg_mono fun π ↦ avg_mono fun y ↦ avg_mono fun f ↦
    e A Tb π y f).trans (le_of_eq_of_le ?_
      (add_le_add (add_le_add (avg_not_prepared_le p) hen) le_rfl))
  simp only [avg_add, avg_const]
  rfl

variable {p} in
/-- **The exceptional weight fits the ledger**: the joint preparation, a disabled extra layer and
the trial surcharge are summands of `bookCost` at the count majorants. -/
theorem exceptional_le_bookCost (n : ℕ) :
    preparedCost n + disabledCost n (singleBound n) +
        1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ ≤
      bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n) := by
  have e : bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n) =
      (preparedCost n + disabledCost n (singleBound n) +
        1024 * ((trialBound n : ℕ) : ℝ≥0∞) * Stopped.limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹) +
      (n * ((2 : ℝ≥0∞) ^ 92)⁻¹ + hwCeiling n (roundBound n)) := by
    unfold bookCost cutCeiling preparedCost
    abel
  rw [e]
  exact le_self_add

end leanSphincs.QuantumGame.Multi.Qrpm
