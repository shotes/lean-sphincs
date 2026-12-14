module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real

@[expose] public section

/-! Tools for the numeric certificates of the signing bound (`Proof/Adaptive/Numbers.lean`): the share of
hash outputs that a counter search rejects, and bounds on powers of ratios of naturals. -/

open ENNReal

namespace leanSphincs.Signing

/-- The share of hash outputs whose 40 digits do not sum to 375. -/
noncomputable def rejectShare : ℝ≥0∞ :=
  1 - (724418366804487518629039186501598504944906880 : ℝ≥0∞) / 2 ^ 160

/-- A lower bound on a power of a ratio of naturals, from an inequality of naturals. -/
theorem le_pow_of_nat {z L : ℝ} {a b c n : ℕ} (hz : z = (b : ℝ) / a) (hL : L = c) (ha : 0 < a)
    (h : c * a ^ n ≤ b ^ n) : L ≤ z ^ n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [hz, hL, div_pow, le_div_iff₀ (by positivity)]
  exact_mod_cast h

/-- An upper bound by a power of two on a power of a ratio of naturals. -/
theorem pow_le_of_nat {z : ℝ} {a b k n : ℕ} (hz : z = (b : ℝ) / a) (ha : 0 < a)
    (h : b ^ n ≤ 2 ^ k * a ^ n) : z ^ n ≤ 2 ^ k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [hz, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h

/-- A ratio of naturals whose `2^a`-th power is at most a half has a negligible `2^32`-th power. -/
theorem pow_le_tiny {x : ℝ} {c d : ℕ} (a b : ℕ) (hx : x = (c : ℝ) / d) (hd : 0 < d)
    (hab : a + b = 32) (hb : 400 ≤ 2 ^ b) (h : 2 * c ^ 2 ^ a ≤ d ^ 2 ^ a) :
    x ^ 2 ^ 32 ≤ (1 / 2) ^ 400 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h2 : x ^ 2 ^ a ≤ 1 / 2 := by
    rw [hx, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast h
  rw [← hab, pow_add, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb)

/-- The reject share as a real number. -/
theorem rejectShare_eq : rejectShare =
    ENNReal.ofReal (1 - 724418366804487518629039186501598504944906880 / 2 ^ 160) := by
  unfold rejectShare
  simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]

end leanSphincs.Signing
