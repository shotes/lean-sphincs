module

public import Proof.Quantum.Curves.Static
public import Proof.Quantum.Bounds.Parallel

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped
open scoped ENNReal

noncomputable section

theorem search_sq (p : Profile) (P q : ℕ) :
    ((q : ℝ≥0∞) * ((P : ℝ≥0∞) * (coeff p : ℝ≥0∞)^2 / 2^160) ^ (2⁻¹ : ℝ))^2 =
      ((↑(P*q*q*coeff p^2) : ℝ≥0∞) / 2^160) := by
  rw [mul_pow, Grades.sq_rpow_inv_two]
  simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
  ring

theorem raw_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    raw p P q ≤ raw p P' q' := by
  have hs : (↑(P*q*q*coeff p^2) : ℝ≥0∞) / 2^160 ≤ ↑(P'*q'*q'*coeff p^2) / 2^160 := by
    gcongr
  rw [← search_sq, ← search_sq] at hs
  have h := ENNReal.rpow_le_rpow hs (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  rw [Grades.rpow_inv_two_sq, Grades.rpow_inv_two_sq] at h
  unfold raw
  exact pow_le_pow_left' (add_le_add (add_le_add h (by gcongr)) le_rfl) _

theorem curve_mono (p : Profile) {P q P' q' : ℕ} (hw : P*q ≤ P'*q') (hq : q ≤ q') :
    curve p P q ≤ curve p P' q' := min_le_min le_rfl (raw_mono p hw hq)

end
end leanSphincs.QuantumGame.Parallel.Qrpm
