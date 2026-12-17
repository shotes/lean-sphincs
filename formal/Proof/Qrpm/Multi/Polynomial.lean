module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Quantum.Multi.Tiers

@[expose] public section

/-!
# Counting signing requests together with coherent rounds

For a work budget `q`, the signer spends at most `q * fSign p` in amplitude, even when the
number of requests exceeds the total allowed by the population table. For positive width this
fits the same `q √P / 2^80` scale as the coherent layers. The resulting squared coefficient is
rounded only once, up to the next integer.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

/-- Integer ceiling of `3 (√2 a(d) + 2^80 fSign)²` at the largest tier. -/
def countedCoeff : Profile → ℕ
  | .standard => 3_994_101_571
  | .automated => 69_235_372

private theorem coeff_le (p : Profile) {d : ℝ≥0∞} (hd : d ≤ tierPrice p 3) :
    3 * (coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2^80 * fSign p)^2 ≤ countedCoeff p := by
  have hs : (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 1414213562374 / 10^12 :=
    root_le_of_le_sq (by ennreal_num)
  let r : Profile → ℕ := fun p ↦ if p = .standard then 1883716328813206 else 563321697999909
  have hr : (6 * (1 + 2^160 * tierPrice p 3 + (2^8)⁻¹)) ^ (2⁻¹ : ℝ) ≤ (r p : ℝ≥0∞) / 10^12 := by
    apply root_le_of_le_sq
    cases p
    · rw [show tierPrice .standard 3 = (564 : ℝ≥0∞) / (1000 * 2^140) from rfl,
        show r .standard = 1883716328813206 from rfl]
      ennreal_num
    · rw [show tierPrice .automated 3 = (807 : ℝ≥0∞) / (1000 * 2^144) from rfl,
        show r .automated = 563321697999909 from rfl]
      ennreal_num
  have hc : coeffAt d ≤ 17 + (2^25)⁻¹ + 6 * ((r p : ℝ≥0∞) / 10^12) :=
    (coeffAt_mono hd).trans (add_le_add le_rfl (mul_le_mul' le_rfl hr))
  calc _ ≤ 3 * ((17 + (2^25)⁻¹ + 6 * ((r p : ℝ≥0∞) / 10^12)) * (1414213562374 / 10^12) +
        2^80 * fSign p)^2 := by gcongr
    _ ≤ _ := by
      cases p <;> simp only [r, fSign, countedCoeff, limit,
        reduceCtorEq, ↓reduceIte] <;> ennreal_num

/-- The polynomial envelope for the combined counting mode. -/
noncomputable def countedBound (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((countedCoeff p * P * q^2 + 155526 * P * q * limit p : ℕ) : ℝ≥0∞) / 2^160 + 1 / 2^12

/-- Crossing either the signing-room or the physical-work ceiling makes the polynomial trivial. -/
theorem counted_one (p : Profile) {P q : ℕ} (hP : 1 ≤ P)
    (h : 2^67 < q ∨ 2 * P * q > 2^151) : 1 ≤ countedBound p P q := by
  have hc : 2^26 ≤ countedCoeff p := by cases p <;> decide
  have hu : 2^160 ≤ countedCoeff p * P * q^2 := by
    rcases h with hq | hw
    · calc (2 : ℕ)^160 = 2^26 * 1 * (2^67)^2 := by norm_num
        _ ≤ _ := by gcongr
    · have hq : 1 ≤ q := Nat.pos_of_ne_zero fun hz ↦ by simp [hz] at hw
      have hpq : 2^150 ≤ P*q := by rw [Nat.mul_assoc] at hw; omega
      calc (2 : ℕ)^160 = 2^10 * 2^150 * 1 := by norm_num
        _ ≤ countedCoeff p * (P*q) * q := Nat.mul_le_mul
          (Nat.mul_le_mul (by omega) hpq) hq
        _ = _ := by ring
  unfold countedBound
  refine le_trans ?_ le_self_add
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast hu.trans (Nat.le_add_right _ _)

/-- The unexpanded estimate pays for at most `q` rounds and at most `q` signatures. -/
theorem counted_poly (p : Profile) {P q : ℕ} (hP : 1 ≤ P) {d : ℝ≥0∞}
    (hd : d ≤ tierPrice p 3) :
    (ampAt p (2^40) (2*P) q d + q * fSign p)^2 ≤ countedBound p P q := by
  let r := (P : ℝ≥0∞) ^ (2⁻¹ : ℝ)
  let a := coeffAt d * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2^80 * fSign p
  have hqr : (q : ℝ≥0∞) * fSign p ≤ q * fSign p * r := le_mul_of_one_le_right' (one_le_root hP)
  have he : (2 : ℝ≥0∞)^80 * (2^80)⁻¹ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  have h : ampAt p (2^40) (2*P) q d + q * fSign p ≤ a * q * r / 2^80 +
      161 * (((2 * P * q * limit p : ℕ) : ℝ≥0∞) * (2^160)⁻¹) ^ (2⁻¹ : ℝ) +
      ((2^40 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2^27)⁻¹ := by
    refine (add_le_add le_rfl hqr).trans_eq ?_
    unfold ampAt a r
    rw [Nat.cast_mul 2 P, Nat.cast_ofNat, root_mul 2 (P : ℝ≥0∞),
      ← mul_one ((q : ℝ≥0∞) * fSign p * _), ← he]
    simp only [div_eq_mul_inv]
    ring
  refine (pow_le_pow_left' h 2).trans ((Multi.Tables.sq_add_three_le ..).trans ?_)
  unfold countedBound
  rw [Nat.cast_add, ENNReal.add_div]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, show r^2 = P from Grades.sq_rpow_inv_two _,
      ← ENNReal.inv_pow, ← pow_mul, show 80 * 2 = 160 from rfl]
    calc _ = 3 * a^2 * (P * (q : ℝ≥0∞)^2 * (2^160)⁻¹) := by ring
      _ ≤ countedCoeff p * (P * (q : ℝ≥0∞)^2 * (2^160)⁻¹) := mul_le_mul' (coeff_le p hd) le_rfl
      _ = _ := by push_cast; simp only [div_eq_mul_inv]; ring
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    push_cast
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)
  · rw [mul_pow, Grades.sq_rpow_inv_two]
    ennreal_num

end leanSphincs.QuantumGame.Multi.Qrpm
