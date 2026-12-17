module

public import Proof.Qrpm.Assembly.BookAccount
public import Proof.Qrpm.Assembly.ShadowPrice

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Book

open Spec Private Stopped StaticWave GraphSigner QuantumBridge Security
  _root_.Quantum _root_.Quantum.Sponge StaticWave.Cut Base.Domination
open scoped ENNReal

noncomputable def price [Params] (d : Multiset ForsPrice.View) : ℝ≥0∞ :=
  6 * Event.qrpmRate (2^79 + (2^79 - 1)) d

theorem price_mono [Params] : Monotone' price := by
  intro d d' hd
  unfold price Event.qrpmRate preimageRateBound
  rw [Event.covCount_div_eq_price, Event.covCount_div_eq_price]
  exact mul_le_mul' le_rfl (add_le_add le_rfl (max_le_max (ForsPrice.price_mono d d' hd) le_rfl))

noncomputable def crossingFee : ℝ≥0∞ := ((2:ℝ≥0∞)^240)⁻¹
noncomputable def guardFee : ℝ≥0∞ := ((2:ℝ≥0∞)^400)⁻¹
noncomputable def baseFee (s : ℕ) : ℝ≥0∞ := ((2:ℝ≥0∞)^42)⁻¹ + s * ((2:ℝ≥0∞)^60)⁻¹

private theorem root120 {a : ℝ≥0∞} (ha : a ≤ crossingFee) :
    a ^ (2⁻¹ : ℝ) ≤ (2 ^ 120 : ℝ≥0∞)⁻¹ := by
  refine (Compare.root_mono ha).trans_eq ?_
  rw [show crossingFee = ((2 ^ 120 : ℝ≥0∞)⁻¹)^2 by
    rw [← ENNReal.inv_pow, ← pow_mul]; rfl]
  exact Grades.rpow_inv_two_sq _

/-- A window charges two low-probability structural crossings, two cell witnesses
and two fresh projections. The addressed H read never crosses a non-exempt target. -/
theorem absorb {a b : ℝ≥0∞} (ha : a ≤ 5 * ((2 : ℝ≥0∞)^120)⁻¹)
    (hb : b ≤ 2 * ((2 : ℝ≥0∞)^120)⁻¹) {n : ℕ} (hn : n ≤ 2^20)
    (s : ℕ) (x r w k : ℝ≥0∞) :
    reserve x r w k (baseFee s + n * a) + n * b * w ^ (2⁻¹ : ℝ) ≤
      reserve x r w k (baseFee (s+1)) := by
  have hn' : (n : ℝ≥0∞) ≤ 2^20 := by exact_mod_cast hn
  have h : (n:ℝ≥0∞) * a + n * b ≤ (2^60 : ℝ≥0∞)⁻¹ :=
    (add_le_add (mul_le_mul' hn' ha) (mul_le_mul' hn' hb)).trans (by ennreal_num)
  unfold reserve
  rw [add_assoc, ← add_mul, add_assoc (baseFee s)]
  refine add_le_add le_rfl (mul_le_mul' ?_ le_rfl)
  refine (add_le_add le_rfl h).trans_eq ?_
  simp only [baseFee, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem guards_small : guardFee ^ (2⁻¹ : ℝ) + guardFee ^ (2⁻¹ : ℝ) ≤
    2 * ((2 : ℝ≥0∞)^120)⁻¹ := by
  rw [two_mul]
  have h := root120 (a := guardFee)
    (ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by decide : 240 ≤ 400)))
  exact add_le_add h h

theorem witness_small : 2 * (Fintype.card Z : ℝ≥0∞)⁻¹ ≤ crossingFee := by
  rw [Load.card_capacity, Nat.cast_pow, Nat.cast_ofNat]
  have h : ((2:ℝ≥0∞)^512)⁻¹ ≤ (2^241)⁻¹ :=
    ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two (by decide))
  exact (mul_le_mul' le_rfl h).trans (by unfold crossingFee; ennreal_num)

theorem crossing_small {e : ℝ≥0∞} (he : e ≤ crossingFee) :
    crossingFee ^ (2⁻¹ : ℝ) + crossingFee ^ (2⁻¹ : ℝ) + (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) +
        2 * e ^ (2⁻¹ : ℝ) ≤ 5 * ((2 : ℝ≥0∞)^120)⁻¹ := by
  have h := root120 (a := crossingFee) le_rfl
  rw [ENNReal.zero_rpow_of_pos (by norm_num), add_zero]
  exact (add_le_add (add_le_add h h) (mul_le_mul' le_rfl (root120 he))).trans (by ennreal_num)

end leanSphincs.QuantumGame.Qrpm.Book
