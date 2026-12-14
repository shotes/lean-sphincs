module

public import Proof.Signing.Numbers

@[expose] public section

/-! The numbers of the correctness bound: a search that rejects all the answers of a cell has
probability at most `2^-509`, and the bound in the adversary's calls. -/

open ENNReal

namespace leanSphincs.Correctness

open Signing

/-- A ratio of naturals whose `2^a`-th power is at most a half has a `2^(a+b)`-th power of at most
`2^-509`, when `509 ≤ 2^b`. -/
theorem pow_le_half_pow {x : ℝ} {c d : ℕ} (a b : ℕ) (hx : x = (c : ℝ) / d) (hd : 0 < d)
    (hb : 509 ≤ 2 ^ b) (h : 2 * c ^ 2 ^ a ≤ d ^ 2 ^ a) :
    x ^ 2 ^ (a + b) ≤ (1 / 2) ^ 509 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h2 : x ^ 2 ^ a ≤ 1 / 2 := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  rw [pow_add, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

theorem ofReal_pow_le {x : ℝ} (hx0 : 0 ≤ x) {n : ℕ} (h : x ^ n ≤ (1 / 2) ^ 509) :
    ENNReal.ofReal x ^ n ≤ (2 : ℝ≥0∞)⁻¹ ^ 509 := by
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ 509 = ENNReal.ofReal ((1 / 2) ^ 509) := by
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_pow hx0, h2]
  exact ENNReal.ofReal_le_ofReal h

/-- A counter search that rejects `2^32` answers in a row: at most `2^-509`. -/
theorem rejectShare_pow_le : rejectShare ^ 2 ^ 32 ≤ (2 : ℝ≥0∞)⁻¹ ^ 509 := by
  rw [rejectShare_eq]
  refine ofReal_pow_le (by norm_num) ?_
  exact pow_le_half_pow (c := 2 ^ 160 - 724418366804487518629039186501598504944906880) (d := 2 ^ 160)
    12 20 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

/-- A randomizer search of the standard profile that rejects `2^31` answers in a row: at most
`2^-509`. -/
theorem landShare_pow_le : (1 - ((2 : ℝ≥0∞) ^ 10)⁻¹) ^ 2 ^ 31 ≤ (2 : ℝ≥0∞)⁻¹ ^ 509 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 10)⁻¹) = ENNReal.ofReal (1 - (2 ^ 10)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg]
  refine ofReal_pow_le (by norm_num) ?_
  exact pow_le_half_pow (c := 1023) (d := 1024) 10 21 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)

/-- The bound in the adversary's calls. -/
theorem bound_le (q n : ℕ) (hn : n ≤ q + 2 ^ 35) :
    (n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 + (n : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤
      ((q : ℝ≥0∞) + 2 ^ 35) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
  have hN : (n : ℝ≥0∞) ≤ (q : ℝ≥0∞) + 2 ^ 35 := by exact_mod_cast hn
  have h1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) + 2 ^ 35 :=
    (one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)).trans le_add_self
  have hsq : (q : ℝ≥0∞) + 2 ^ 35 ≤ ((q : ℝ≥0∞) + 2 ^ 35) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left' h1
  have hhalf : (2 : ℝ≥0∞)⁻¹ ^ 508 = (2 : ℝ≥0∞)⁻¹ ^ 509 + (2 : ℝ≥0∞)⁻¹ ^ 509 := by
    rw [pow_succ _ 508, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  rw [hhalf, mul_add, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow,
    mul_comm ((2 ^ 509 : ℝ≥0∞)⁻¹) ((n : ℝ≥0∞) ^ 2)]
  exact add_le_add (mul_le_mul' (hN.trans hsq) le_rfl)
    (mul_le_mul' (pow_le_pow_left' hN 2) le_rfl)

/-- The bound in the adversary's calls, when it makes at least one: `q + 2^35 ≤ 2^36 · q`. -/
theorem bound_le_sq (q n : ℕ) (hq : 1 ≤ q) (hn : n ≤ q + 2 ^ 35) :
    (n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 509 + (n : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ (q : ℝ≥0∞) ^ 2 / 2 ^ 436 := by
  refine (bound_le q n hn).trans ?_
  have hc : (q : ℝ≥0∞) + 2 ^ 35 ≤ 2 ^ 36 * q := by
    have : q + 2 ^ 35 ≤ 2 ^ 36 * q := by omega
    exact_mod_cast this
  calc ((q : ℝ≥0∞) + 2 ^ 35) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508
      ≤ (2 ^ 36 * q) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by gcongr
    _ = (q : ℝ≥0∞) ^ 2 * ((2 * (2 : ℝ≥0∞)⁻¹) ^ 72 * (2 : ℝ≥0∞)⁻¹ ^ 436) := by ring
    _ = (q : ℝ≥0∞) ^ 2 / 2 ^ 436 := by
        rw [ENNReal.mul_inv_cancel two_ne_zero (by simp), one_pow, one_mul,
          div_eq_mul_inv, ENNReal.inv_pow]

end leanSphincs.Correctness
