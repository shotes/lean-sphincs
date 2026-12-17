module

public import Mathlib.Basic.ENNReal.Inv

@[expose] public section

/-!
# The numbers of the randomizer cutoff

`L = 2^20` consecutive randomizers each miss with probability `1023/1024`. The single window
misses throughout with probability `(1023/1024)^(2^20) < 2^-1440` (`singleMiss_numeric`). A union
over the `2^320 · 2^160 = 2^480` messages and starts gives `< 2^-960` (`fixedPair_numeric`); a
further union over the `2^160` roots gives `2^640 · (1023/1024)^(2^20) < 2^-800`
(`rootUnion_numeric`). All three reduce to the one integer inequality
`1023^(2^20) · 2^1440 < 1024^(2^20)` (`miss_window_nat`).

That inequality is never evaluated as a power with a millionth exponent: twenty squarings of a
dyadic upper bound `m · 2^-e` of `(1023/1024)^(2^k)`, each rounded upwards to a mantissa below
`2^64` (`sq_step`, `pow_two_pow_step`), end at `2^-1542 · m₂₀ < 2^-1440`.
-/

open scoped ENNReal

namespace leanSphincs.Quantum.Windows

/-- Squaring a dyadic upper bound: from `a / b ≤ m / 2^e` and `m² / 2^(2e) ≤ m' / 2^e'`,
`a² / b² ≤ m' / 2^e'`. -/
theorem sq_step {a b m e m' e' : ℕ} (h : a * 2 ^ e ≤ m * b)
    (hm : m ^ 2 * 2 ^ e' ≤ m' * 2 ^ (2 * e)) : a ^ 2 * 2 ^ e' ≤ m' * b ^ 2 := by
  have h2 : (a * 2 ^ e) ^ 2 ≤ (m * b) ^ 2 := Nat.pow_le_pow_left h 2
  refine Nat.le_of_mul_le_mul_right (c := 2 ^ (2 * e)) ?_ (by positivity)
  calc a ^ 2 * 2 ^ e' * 2 ^ (2 * e) = (a * 2 ^ e) ^ 2 * 2 ^ e' := by ring
    _ ≤ (m * b) ^ 2 * 2 ^ e' := Nat.mul_le_mul_right _ h2
    _ = m ^ 2 * 2 ^ e' * b ^ 2 := by ring
    _ ≤ m' * 2 ^ (2 * e) * b ^ 2 := Nat.mul_le_mul_right _ hm
    _ = m' * b ^ 2 * 2 ^ (2 * e) := by ring

/-- One squaring of `(x/y)^(2^k)`. -/
theorem pow_two_pow_step {x y k m e : ℕ} (m' e' : ℕ) (h : x ^ 2 ^ k * 2 ^ e ≤ m * y ^ 2 ^ k)
    (hm : m ^ 2 * 2 ^ e' ≤ m' * 2 ^ (2 * e)) :
    x ^ 2 ^ (k + 1) * 2 ^ e' ≤ m' * y ^ 2 ^ (k + 1) := by
  rw [pow_succ (2 : ℕ) k, pow_mul, pow_mul]
  exact sq_step h hm

/-- A dyadic upper bound below `2^-c` gives the strict integer comparison. -/
theorem lt_of_dyadic {A B M e c : ℕ} (h : A * 2 ^ e ≤ M * B) (hB : 0 < B)
    (hM : M * 2 ^ c < 2 ^ e) : A * 2 ^ c < B := by
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ e) ?_
  calc A * 2 ^ c * 2 ^ e = A * 2 ^ e * 2 ^ c := by ring
    _ ≤ M * B * 2 ^ c := Nat.mul_le_mul_right _ h
    _ = M * 2 ^ c * B := by ring
    _ < 2 ^ e * B := Nat.mul_lt_mul_of_pos_right hM hB
    _ = B * 2 ^ e := by ring

/-- Twenty rounded squarings of `x / y ≤ 1023 / 2^10`. Stated for symbolic `x` and `y`, so that no
power with a millionth exponent is ever evaluated. -/
theorem miss_chain {x y : ℕ} (h : x * 2 ^ 10 ≤ 1023 * y) :
    x ^ 2 ^ 20 * 2 ^ 1542 ≤ 17923182562010001346 * y ^ 2 ^ 20 := by
  have h0 : x ^ 2 ^ 0 * 2 ^ 10 ≤ 1023 * y ^ 2 ^ 0 := by rw [pow_zero, pow_one, pow_one]; exact h
  have h1 := pow_two_pow_step 1046529 20 h0 (by decide +kernel)
  have h2 := pow_two_pow_step 1095222947841 40 h1 (by decide +kernel)
  have h3 := pow_two_pow_step 18303120505943753152 64 h2 (by decide +kernel)
  have h4 := pow_two_pow_step 18160615169619522510 64 h3 (by decide +kernel)
  have h5 := pow_two_pow_step 17878924433556795442 64 h4 (by decide +kernel)
  have h6 := pow_two_pow_step 17328583170208904246 64 h5 (by decide +kernel)
  have h7 := pow_two_pow_step 16278200287649052526 64 h6 (by decide +kernel)
  have h8 := pow_two_pow_step 14364583990866390908 64 h7 (by decide +kernel)
  have h9 := pow_two_pow_step 11185782835505061097 64 h8 (by decide +kernel)
  have h10 := pow_two_pow_step 13565725977778827000 65 h9 (by decide +kernel)
  have h11 := pow_two_pow_step 9976227813907973835 66 h10 (by decide +kernel)
  have h12 := pow_two_pow_step 10790535283333287643 69 h11 (by decide +kernel)
  have h13 := pow_two_pow_step 12623978652883857572 75 h12 (by decide +kernel)
  have h14 := pow_two_pow_step 17278370252406264582 87 h13 (by decide +kernel)
  have h15 := pow_two_pow_step 16183998508697385827 110 h14 (by decide +kernel)
  have h16 := pow_two_pow_step 14198809648083765666 156 h15 (by decide +kernel)
  have h17 := pow_two_pow_step 10929093753181484455 248 h16 (by decide +kernel)
  have h18 := pow_two_pow_step 12950262635894065658 433 h17 (by decide +kernel)
  have h19 := pow_two_pow_step 18183078994157517833 803 h18 (by decide +kernel)
  exact pow_two_pow_step 17923182562010001346 1542 h19 (by decide +kernel)

/-- `(1023/1024)^(2^20) < 2^-1440`, as integers. -/
theorem miss_window_nat : 1023 ^ 2 ^ 20 * 2 ^ 1440 < 1024 ^ 2 ^ 20 :=
  lt_of_dyadic (miss_chain (x := 1023) (y := 1024) (by norm_num)) (pow_pos (by norm_num) _)
    (by decide +kernel)

/-- An integer inequality `1023^L · 2^c < 1024^L` with `a + e ≤ c` gives
`2^a · (1023/1024)^L < 2^-e`. -/
theorem two_pow_mul_miss_lt {a e c L : ℕ} (hc : a + e ≤ c) (hL : 1023 ^ L * 2 ^ c < 1024 ^ L) :
    (2 : ℝ≥0∞) ^ a * ((1023 : ℝ≥0∞) / 1024) ^ L < (2 ^ e)⁻¹ := by
  have h : 1023 ^ L * 2 ^ (a + e) < 1024 ^ L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hc)) hL
  rw [← one_div, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), div_eq_mul_inv, mul_pow,
    ← ENNReal.inv_pow]
  calc (2 : ℝ≥0∞) ^ a * (1023 ^ L * (1024 ^ L)⁻¹) * 2 ^ e
      = ((1023 ^ L * 2 ^ (a + e) : ℕ) : ℝ≥0∞) / ((1024 ^ L : ℕ) : ℝ≥0∞) := by
        push_cast; rw [div_eq_mul_inv, pow_add]; ring
    _ < 1 := by
        rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
        exact_mod_cast h

/-- The single window: `(1023/1024)^(2^20) < 2^-1440`. -/
theorem singleMiss_numeric : ((1023 : ℝ≥0∞) / 1024) ^ 2 ^ 20 < (2 ^ 1440)⁻¹ := by
  have h := two_pow_mul_miss_lt (a := 0) (e := 1440) (by norm_num) miss_window_nat
  rwa [pow_zero, one_mul] at h

/-- The fixed-pair cutoff: `2^480 · (1023/1024)^(2^20) < 2^-960`. -/
theorem fixedPair_numeric : (2 : ℝ≥0∞) ^ 480 * ((1023 : ℝ≥0∞) / 1024) ^ 2 ^ 20 < (2 ^ 960)⁻¹ :=
  two_pow_mul_miss_lt (a := 480) (e := 960) (by norm_num) miss_window_nat

/-- The root-union cutoff: `2^640 · (1023/1024)^(2^20) < 2^-800`. -/
theorem rootUnion_numeric : (2 : ℝ≥0∞) ^ 640 * ((1023 : ℝ≥0∞) / 1024) ^ 2 ^ 20 < (2 ^ 800)⁻¹ :=
  two_pow_mul_miss_lt (a := 640) (e := 800) (by norm_num) miss_window_nat

end leanSphincs.Quantum.Windows
