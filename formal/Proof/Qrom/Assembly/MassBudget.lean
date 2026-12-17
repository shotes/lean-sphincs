module

public import Proof.Qrom.Assembly.MassSources
public import Proof.Quantum.Curves.Rates

@[expose] public section

/-!
# The QROM hidden masses in the scalar budget

The graded hybrid `uavg_win_runtime1R_le_graded_total` pays `√(4 q μ) + √ν` for the averaged
sponge mass `μ` and read mass `ν`. With one source per call (`uavg_spongeMass_le`,
`uavg_readMass_le`): `μ ≤ q κ`, `ν ≤ c κ`.

* `hidden_amp_eq`: `√(4 q (q κ)) = 2 q √κ`, the amplitude form of the scalar ledger;
* `hidden_amp_le_budget`: at `κ = 2^-160 + κ'` with `κ' ≤ 2^-160`, at most
  `(Curves.Qrom.budget p q).hidden = 3 q / 2^80`, both profiles;
* `hidden_amp_rate_le_budget`: at `κ = hiddenRate` exactly;
* `read_amp_le_budget`: `√(c · 2^-160) ≤ 2^-42 = (Curves.Qrom.budget p q).reads` for
  `c ≤ 2^60` classical calls.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrom.Mass

open Spec

theorem sq_rpow_inv_two (x : ℝ≥0∞) : (x ^ 2) ^ (2⁻¹ : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The hidden amplitude**: `√(4 q (q κ)) = 2 q √κ`. -/
theorem hidden_amp_eq (q : ℕ) (κ : ℝ≥0∞) :
    (4 * ((q : ℝ≥0∞) * (q * κ))) ^ (2⁻¹ : ℝ) = 2 * q * κ ^ (2⁻¹ : ℝ) := by
  rw [show 4 * ((q : ℝ≥0∞) * (q * κ)) = (2 * q) ^ 2 * κ by ring,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq_rpow_inv_two]

/-- **The hidden amplitude in the QROM budget**, both profiles. -/
theorem hidden_amp_le_budget (p : Profile) (q : ℕ) {κ : ℝ≥0∞} (hκ : κ ≤ (2 ^ 160)⁻¹) :
    (4 * ((q : ℝ≥0∞) * (q * ((2 ^ 160)⁻¹ + κ)))) ^ (2⁻¹ : ℝ) ≤
      (Curves.Qrom.budget p q).hidden := by
  rw [hidden_amp_eq]
  exact Curves.Qrom.hidden_le p q hκ

/-- **The hidden amplitude at one source per call** (`κ = hiddenRate = 2^-160`). -/
theorem hidden_amp_rate_le_budget (p : Profile) (q : ℕ) :
    (4 * ((q : ℝ≥0∞) * (q * hiddenRate))) ^ (2⁻¹ : ℝ) ≤ (Curves.Qrom.budget p q).hidden := by
  refine le_trans ?_ (hidden_amp_le_budget p q (κ := 0) zero_le)
  rw [add_zero, hiddenRate]

/-- **The read amplitude in the QROM budget**: `√(c · 2^-160) ≤ 2^-42` for `c ≤ 2^60`. -/
theorem read_amp_le_budget (p : Profile) (q : ℕ) {c : ℕ} (hc : c ≤ 2 ^ 60) :
    ((c : ℝ≥0∞) * hiddenRate) ^ (2⁻¹ : ℝ) ≤ (Curves.Qrom.budget p q).reads := by
  have hc' : (c : ℝ≥0∞) ≤ 2 ^ 60 := by exact_mod_cast hc
  have h : (c : ℝ≥0∞) * hiddenRate ≤ ((2 ^ 42 : ℝ≥0∞)⁻¹) ^ 2 := by
    calc (c : ℝ≥0∞) * hiddenRate ≤ 2 ^ 60 * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
          rw [hiddenRate]; gcongr
      _ ≤ ((2 ^ 42 : ℝ≥0∞)⁻¹) ^ 2 := by
          rw [← ENNReal.inv_pow, ← pow_mul,
            show (2 : ℝ≥0∞) ^ 160 = 2 ^ 60 * 2 ^ 100 by rw [← pow_add],
            ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
          exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) (by norm_num))
  calc ((c : ℝ≥0∞) * hiddenRate) ^ (2⁻¹ : ℝ) ≤ (((2 ^ 42 : ℝ≥0∞)⁻¹) ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = (Curves.Qrom.budget p q).reads := by rw [sq_rpow_inv_two]; rfl

end leanSphincs.QuantumGame.Qrom.Mass

end
