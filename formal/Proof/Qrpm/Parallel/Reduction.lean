module

public import Proof.Qrpm.Parallel.Instances
public import Proof.Qrpm.Parallel.Ledger
public import Proof.Qrpm.Parallel.Polynomial
public import Proof.Qrpm.Parallel.Private

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Model Spec Private QuantumBridge QuantumGame.Qrpm StaticWave
open scoped ENNReal

variable {P q : ℕ} (p : Profile)

/-- The fixed public experiment, after projection but before the two private hops. -/
noncomputable def frozenAmount (P q : ℕ) : ℝ≥0∞ :=
  bookRow p P q + unusableRow + contactRow p P q + windowRow p P q + groupedRow p P q +
    projectionRow p

theorem static_bound (b : Adversary P Ports)
    (hf : avg (Load.frozenWin p (serial P b)) ^ (2⁻¹ : ℝ) ≤ frozenAmount p P q) :
    frozenRest p (serial P b) ^ (2⁻¹ : ℝ) ≤ frozenAmount p P q + staticRow p := by
  unfold frozenRest
  simp only [add_assoc]
  refine (Curves.root_add_le _ _).trans (add_le_add hf ?_)
  unfold staticRow
  simp only [add_assoc, le_refl]

/-- There is no positive-work assumption on the width or the depth. -/
theorem public_bound {a : Adversary P Ports} (ha : Bounded a q p.limit)
    (hf : P*q ≤ 2^151 → ∀ b : Adversary P Ports, Bounded b q p.limit →
      avg (Load.frozenWin p (serial P b)) ^ (2⁻¹ : ℝ) ≤ frozenAmount p P q) :
    rpmWin p a ≤ curve p P q := by
  have h1 : rpmWin p a ≤ 1 := by
    rw [rpmWin_eq, permutationWin]
    exact avg_le fun _ ↦ avg_le fun _ ↦ Compare.win_le_one _ _ _
  rcases le_or_gt (P*q) (2^151) with hw | hw
  · obtain ⟨b,hb,h⟩ := sampledWin_to_frozenWin p ha
    exact le_min h1 (h.trans ((pow_le_pow_left' (add_le_add
      (static_bound p b (hf hw b hb)) le_rfl) 2).trans (ledger_sq_le p P q)))
  · rw [curve_large p hw]
    exact h1

end leanSphincs.QuantumGame.Parallel.Qrpm
