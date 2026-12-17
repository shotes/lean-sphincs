module

public import Proof.Quantum.Curves.Static

@[expose] public section

/-!
# Rational constants of the parallel QRPM ledger

Scalar arithmetic only; nothing here is a statement about a game. `u = 2^-160`, `ρ u` is the
certified expected price `Curves.priceBound p` and `s = p.limit`.

* `portRateAt c = √(6 (u + c + 2^-168))`: the per-port fresh amplitude rate at price `c`;
  `rate_le`: at most `rateCoeff p / 2^80` for `c ≤ priceBound p` (`293/100` standard,
  `393/100` automated).
* `entry_le`: the static verifier credit at entry,
  `4096 √(6 (1 + ρ + 2^-8) u) + 2^-42 + s 2^-60 ≤ 2^-33`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Curves
open scoped ENNReal

noncomputable section

/-- The per-port fresh amplitude rate `√(6 (u + c + 2^-168))` at price `c`. -/
def portRateAt (c : ℝ≥0∞) : ℝ≥0∞ :=
  (6 * (((2 : ℝ≥0∞) ^ 160)⁻¹ + c + ((2 : ℝ≥0∞) ^ 168)⁻¹)) ^ (2⁻¹ : ℝ)

/-- The rate at the certified price bound, `√(6 (1 + ρ + 2^-8) u)`. -/
def portRate (p : Profile) : ℝ≥0∞ := portRateAt (priceBound p)

/-- A rational upper bound of `2^80 · portRate p`. -/
def rateCoeff : Profile → ℝ≥0∞
  | .standard => 293 / 100
  | .automated => 393 / 100

theorem rate_mono {c c' : ℝ≥0∞} (h : c ≤ c') : portRateAt c ≤ portRateAt c' := by
  unfold portRateAt
  gcongr

theorem portRate_le (p : Profile) : portRate p ≤ rateCoeff p / 2 ^ 80 := by
  refine root_le_of_le_sq ?_
  cases p <;> simp only [priceBound, rateCoeff] <;> ennreal_num

theorem rate_le (p : Profile) {c : ℝ≥0∞} (hc : c ≤ priceBound p) :
    portRateAt c ≤ rateCoeff p / 2 ^ 80 :=
  (rate_mono hc).trans (portRate_le p)

theorem profileLimit_le (p : Profile) : p.limit ≤ 2 ^ 26 := by
  cases p <;> decide

/-- **Static verifier credit at entry**: `4096 √(6 (u + c + 2^-168)) + 2^-42 + s 2^-60 ≤ 2^-33`
for every price `c ≤ priceBound p`. -/
theorem entry_le (p : Profile) {c : ℝ≥0∞} (hc : c ≤ priceBound p) :
    4096 * portRateAt c + ((2 : ℝ≥0∞) ^ 42)⁻¹ + (p.limit : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 60)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 33)⁻¹ := by
  have hs : (p.limit : ℝ≥0∞) ≤ 2 ^ 26 := by exact_mod_cast profileLimit_le p
  calc _ ≤ 4096 * (rateCoeff p / 2 ^ 80) + ((2 : ℝ≥0∞) ^ 42)⁻¹ + 2 ^ 26 * ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
        gcongr
        exact rate_le p hc
    _ ≤ _ := by cases p <;> simp only [rateCoeff] <;> ennreal_num

/-- `entry_le` at the certified price bound itself. -/
theorem portEntry_le (p : Profile) :
    4096 * portRate p + ((2 : ℝ≥0∞) ^ 42)⁻¹ + (p.limit : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 60)⁻¹ ≤
      ((2 : ℝ≥0∞) ^ 33)⁻¹ :=
  entry_le p le_rfl

end
end leanSphincs.QuantumGame.Parallel.Qrpm
