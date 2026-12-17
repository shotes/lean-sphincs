module

public import Proof.Qrpm.Assembly.BookCharge
public import Proof.Qrpm.Parallel.Ledger

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Stopped StaticWave StaticWave.Cut Security Parallel.Qrpm Base.Domination
open scoped ENNReal

/-- Per-port squared rate, including both cross-capacity charges. -/
noncomputable def price6 [Params] (d : Multiset ForsPrice.View) : ℝ≥0∞ :=
  6 * (((2 : ℝ≥0∞) ^ 160)⁻¹ + ForsPrice.price d + ((2 : ℝ≥0∞) ^ 168)⁻¹)

theorem price6_mono [Params] : Monotone' price6 := by
  intro d d' hd
  exact mul_le_mul' le_rfl (add_le_add (add_le_add le_rfl (ForsPrice.price_mono d d' hd)) le_rfl)

theorem forecast6 (p : Profile) :
    letI := p.params
    forecast price6 0 p.limit ^ (2⁻¹ : ℝ) ≤ portRate p := by
  let _ := p.params
  have e : price6 = fun d ↦ 6 * (((2 : ℝ≥0∞)^160)⁻¹ + (2^168)⁻¹ + ForsPrice.price d) := by
    funext d
    exact congrArg (6 * ·) (add_right_comm _ _ _)
  rw [e, forecast_rate, add_right_comm]
  exact rate_mono (forecast_price_le p (le_refl p.limit))

/-- Only the grouped adversary coefficient scales with width. The verifier is scalar. -/
theorem initial6 (p : Profile) (P q : ℕ) (w : ℝ≥0∞) :
    letI := p.params
    reserve 0 (forecast price6 0 p.limit * w) w
      (2^12 + q * (6 * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ))) ((2^42)⁻¹ + p.limit * (2^60)⁻¹) ≤
      bookRow p P q * w ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  unfold reserve
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add,
    ENNReal.mul_rpow_of_nonneg _ w (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc, ← add_mul]
  refine mul_le_mul_left ((add_le_add (mul_le_mul_right (forecast6 p) _) le_rfl).trans ?_) _
  unfold bookRow
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (portEntry_le p))
  ring

end leanSphincs.QuantumGame.Qrpm.Book
