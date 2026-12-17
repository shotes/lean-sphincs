module

public import Proof.Qrpm.Parallel.Tables.Data

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

private theorem boundary_valid (p : Profile) (m : Mode) : ∀ i : Fin 6,
    boundaryTest p m i = true := by
  cases p <;> cases m <;> decide +kernel

/-- The listed last width is exact for the half bound: it satisfies the upper certificate
and its successor the strict lower certificate. -/
theorem width_boundary (p : Profile) (m : Mode) (i : Fin 6) :
    raw p (slots m (lastWidth p m i)) (depth i) ≤ 2⁻¹ ∧
      2⁻¹ < raw p (slots m (lastWidth p m i + 1)) (depth i) := by
  have h := boundary_valid p m i
  rw [boundaryTest, decide_eq_true_eq] at h
  rw [show (2 : ℝ≥0∞)⁻¹ = Certificate.dyad 1 1 by simp [Certificate.dyad]]
  exact ⟨raw_le (by simpa only [one_mul, pow_one] using h.1),
    lt_raw (by simpa only [one_mul, pow_one] using h.2)⟩

private theorem boundary72_valid (p : Profile) (m : Mode) : boundaryTest72 p m = true := by
  cases p <;> cases m <;> decide +kernel

/-- The same exact boundary at the supplemental depth `depth72`. -/
theorem width_boundary72 (p : Profile) (m : Mode) :
    raw p (slots m (lastWidth72 p m)) depth72 ≤ 2⁻¹ ∧
      2⁻¹ < raw p (slots m (lastWidth72 p m + 1)) depth72 := by
  have h := boundary72_valid p m
  rw [boundaryTest72, decide_eq_true_eq] at h
  rw [show (2 : ℝ≥0∞)⁻¹ = Certificate.dyad 1 1 by simp [Certificate.dyad]]
  exact ⟨raw_le (by simpa only [one_mul, pow_one] using h.1),
    lt_raw (by simpa only [one_mul, pow_one] using h.2)⟩

end leanSphincs.QuantumGame.Parallel.Qrpm
