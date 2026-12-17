module

public import Proof.Qrpm.Decouple
public import Proof.Quantum.Stopped.GradesBudget

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open Spec Compare Stopped.Grades
open scoped ENNReal

private theorem small_part {a : ℝ≥0∞} {n : ℕ} (h : a * 2 ^ 256 ≤ 2 ^ n) :
    a * (2 ^ n)⁻¹ ≤ (2 ^ 256)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le, mul_right_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact h)

private theorem M_le : M ≤ 2 ^ 184 := by
  unfold M
  exact_mod_cast edge_bound

private theorem two_parts {x y : ℝ≥0∞} (hx : x ≤ (2 ^ 256)⁻¹) (hy : y ≤ (2 ^ 256)⁻¹) :
    x + y ≤ 4 / 2 ^ 256 := by
  refine (add_le_add hx hy).trans ?_
  rw [← two_mul, div_eq_mul_inv]
  gcongr
  norm_num

private theorem powers {m n : ℕ} (h : m + 256 ≤ n) :
    (2 : ℝ≥0∞) ^ m * 2 ^ 256 ≤ 2 ^ n := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem shakeHit_le : shakeHit ≤ 4 / 2 ^ 256 := by
  refine two_parts le_rfl (small_part ?_)
  refine (mul_le_mul_left (mul_le_mul_right M_le _) _).trans ?_
  rw [← pow_succ']
  exact powers (by decide)

theorem shakeBad_le : shakeBad ≤ 4 / 2 ^ 256 := by
  refine two_parts (small_part ?_) (small_part ?_)
  · refine (mul_le_mul_left (pow_le_pow_left' M_le 2) _).trans ?_
    rw [← pow_mul]
    exact powers (by decide)
  · exact (mul_le_mul_left M_le _).trans (powers (by decide))

theorem prfHit_le : prfHit ≤ 4 / 2 ^ 256 :=
  two_parts le_rfl (small_part (powers (by decide)))

theorem prfBad_le : prfBad ≤ 4 / 2 ^ 256 := by
  rw [← add_zero prfBad]
  refine two_parts (small_part ?_) zero_le
  rw [← pow_mul]
  exact powers (by decide)

private theorem scaled_root {x u c : ℝ≥0∞} (hx : x ≤ 4 / 2 ^ 256) (hu : u * 4 ≤ c ^ 2) :
    (u * x) ^ (2⁻¹ : ℝ) ≤ c / 2 ^ 128 := by
  refine (root_mono ((mul_le_mul_right hx u).trans ?_)).trans_eq (rpow_inv_two_sq _)
  rw [← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
    ← pow_mul, show 128 * 2 = (256 : ℕ) from rfl]
  exact mul_le_mul_left hu _

/-- This charges even exhaustive 32-bit signing searches at the original permutation, with
`s ≤ 2^26` requests: the signing term `√(s 2^35 δ) ≤ 2^32 / 2^128`. Neither the six-port
simulation nor a guessed split of the query budget is needed. -/
theorem hop_le (p : Profile) (q : ℕ) {δ β : ℝ≥0∞} (hδ : δ ≤ 4 / 2 ^ 256)
    (hβ : β ≤ 4 / 2 ^ 256) :
    cost q p.limit δ + β ^ (2⁻¹ : ℝ) ≤ (4 * (q : ℝ≥0∞) + 2 ^ 33) / 2 ^ 128 := by
  have hs : (p.limit : ℝ≥0∞) ≤ 2 ^ 26 := by
    exact_mod_cast (show p.limit ≤ 2 ^ 26 by cases p <;> decide)
  have sign : ((p.limit : ℝ≥0∞) * (2 ^ 35 * δ)) ^ (2⁻¹ : ℝ) ≤ 2 ^ 32 / 2 ^ 128 := by
    rw [← mul_assoc]
    refine scaled_root hδ ?_
    exact (mul_le_mul_left (mul_le_mul_left hs _) _).trans (by norm_num)
  have raw {x : ℝ≥0∞} (hx : x ≤ 4 / 2 ^ 256) : x ^ (2⁻¹ : ℝ) ≤ 2 / 2 ^ 128 := by
    simpa only [one_mul] using scaled_root (u := 1) (c := 2) hx (by norm_num)
  unfold cost
  refine (add_le_add (add_le_add (add_le_add (add_le_add
    (scaled_root (c := 64) hδ (by norm_num)) (mul_le_mul_right (raw hδ) _)) sign)
    (scaled_root (c := 2 ^ 16) hδ (by norm_num))) (raw hβ)).trans ?_
  simp only [div_eq_mul_inv, ← mul_assoc, ← add_mul]
  apply mul_le_mul_left
  calc
    _ = 4 * (q : ℝ≥0∞) + (64 + 2 ^ 32 + 2 ^ 16 + 2) := by ring
    _ ≤ _ := add_le_add le_rfl (by norm_num)

theorem loss_le (p : Profile) (q : ℕ) :
    loss q p.limit ≤ (8 * (q : ℝ≥0∞) + 2 ^ 34) / 2 ^ 128 := by
  refine (add_le_add (hop_le p q prfHit_le prfBad_le) (hop_le p q shakeHit_le shakeBad_le)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

end leanSphincs.QuantumGame.Qrpm
