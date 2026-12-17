module

public import Proof.Quantum.Selection.Keys
public import Proof.Quantum.Selection.Rate

@[expose] public section

/-!
# The numbers of the selection cutoff

One kernel comparison of big numbers (`tail_nat`): `(2047/2048)^(2^19) ≤ 2^-369`. With the active
keys, fewer than `2^31`, this gives the bad-table bounds
`(2^30 + 2^25 + 2^20) · (2047/2048)^(2^19) ≤ 2^-337` (automated) and
`(2^20 + 2^15 + 2^10) · (2047/2048)^(2^19) ≤ 2^-347` (standard); with a union over all `2^160`
messages of a key, `2^-177` and `2^-187`. The rate `2047/2048` bounds the actual rejection
`2017/2018` of a fresh trial, and also that after at most `N / 2^18` exposed states of `N`
(`exposed_rate_le`), so the exposed estimates reuse the same bounds.
-/

open ENNReal

namespace leanSphincs.Quantum.Selection

/-- From `k · p^L · 2^e ≤ q^L` to `k · (p/q)^L ≤ 2^-e`. -/
theorem mul_div_pow_le_of_nat {k p q e L : ℕ} (hq : q ≠ 0) (h : k * p ^ L * 2 ^ e ≤ q ^ L) :
    (k : ℝ≥0∞) * ((p : ℝ≥0∞) / q) ^ L ≤ ((2 : ℝ≥0∞) ^ e)⁻¹ := by
  have hq0 : ((q : ℝ≥0∞) ^ L) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  have hqt : ((q : ℝ≥0∞) ^ L) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← mul_assoc, ← div_eq_mul_inv,
    ENNReal.div_le_iff hq0 hqt, mul_comm ((2 : ℝ≥0∞) ^ e)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast h

set_option exponentiation.threshold 1048576 in
/-- The tail of `2^19` rejections at the uniform rate: `(2047/2048)^(2^19) ≤ 2^-369`. -/
theorem tail_nat : 2047 ^ (2 ^ 19) * 2 ^ 369 ≤ 2048 ^ (2 ^ 19) := by
  decide

/-- From `k · 2^e ≤ 2^369` to `k · 2047^(2^19) · 2^e ≤ 2048^(2^19)`. -/
theorem le_of_tail {k e : ℕ} (h : k * 2 ^ e ≤ 2 ^ 369) :
    k * 2047 ^ (2 ^ 19) * 2 ^ e ≤ 2048 ^ (2 ^ 19) := by
  have ht := tail_nat
  generalize 2047 ^ (2 ^ 19) = a at ht ⊢
  generalize 2048 ^ (2 ^ 19) = b at ht
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right a h).trans (by rw [Nat.mul_comm]; exact ht)

set_option exponentiation.threshold 512 in
theorem automated_nat : (2 ^ 30 + 2 ^ 25 + 2 ^ 20) * 2047 ^ (2 ^ 19) * 2 ^ 337 ≤ 2048 ^ (2 ^ 19) :=
  le_of_tail (by norm_num)

set_option exponentiation.threshold 512 in
theorem standard_nat : (2 ^ 20 + 2 ^ 15 + 2 ^ 10) * 2047 ^ (2 ^ 19) * 2 ^ 347 ≤ 2048 ^ (2 ^ 19) :=
  le_of_tail (by norm_num)

set_option exponentiation.threshold 512 in
theorem automated_messages_nat :
    (2 ^ 30 + 2 ^ 25 + 2 ^ 20) * 2 ^ 160 * 2047 ^ (2 ^ 19) * 2 ^ 177 ≤ 2048 ^ (2 ^ 19) :=
  le_of_tail (by norm_num)

set_option exponentiation.threshold 512 in
theorem standard_messages_nat :
    (2 ^ 20 + 2 ^ 15 + 2 ^ 10) * 2 ^ 160 * 2047 ^ (2 ^ 19) * 2 ^ 187 ≤ 2048 ^ (2 ^ 19) :=
  le_of_tail (by norm_num)

/-- The automated key's bad-table bound: `2^-337`. -/
theorem automated_bound :
    ((@keyBound automatedUsersKey : ℕ) : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) ≤
      ((2 : ℝ≥0∞) ^ 337)⁻¹ := by
  rw [keyBound_automated]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) automated_nat

/-- The standard key's bad-table bound: `2^-347`. -/
theorem standard_bound :
    ((@keyBound standardUsersKey : ℕ) : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) ≤
      ((2 : ℝ≥0∞) ^ 347)⁻¹ := by
  rw [keyBound_standard]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) standard_nat

/-- The automated key's bound with a union over all `2^160` messages: `2^-177`. -/
theorem automated_messages_bound :
    ((@keyBound automatedUsersKey * 2 ^ 160 : ℕ) : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) ≤
      ((2 : ℝ≥0∞) ^ 177)⁻¹ := by
  rw [keyBound_automated]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) automated_messages_nat

/-- The standard key's bound with a union over all `2^160` messages: `2^-187`. -/
theorem standard_messages_bound :
    ((@keyBound standardUsersKey * 2 ^ 160 : ℕ) : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ (2 ^ 19) ≤
      ((2 : ℝ≥0∞) ^ 187)⁻¹ := by
  rw [keyBound_standard]
  exact_mod_cast mul_div_pow_le_of_nat (by decide) standard_messages_nat

/-- From `a · q ≤ p · b` to `a / b ≤ p / q`. -/
theorem div_le_div_of_nat {a b p q : ℕ} (hb : b ≠ 0) (hq : q ≠ 0) (h : a * q ≤ p * b) :
    (a : ℝ≥0∞) / b ≤ (p : ℝ≥0∞) / q := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb) (ENNReal.natCast_ne_top _), mul_comm,
    ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hq))
      (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm (b : ℝ≥0∞)]
  exact_mod_cast h

/-- The rate after `d` exposures: if `2018 B ≤ 2017 N` and `2^18 d ≤ N`, then
`B / (N − d) ≤ 2047/2048`. -/
theorem exposed_rate_le {B N d : ℕ} (hN : 0 < N) (hB : 2018 * B ≤ 2017 * N)
    (hd : 2 ^ 18 * d ≤ N) :
    (B : ℝ≥0∞) / (N - d : ℕ) ≤ (2047 : ℝ≥0∞) / 2048 := by
  have h := div_le_div_of_nat (a := B) (b := N - d) (p := 2047) (q := 2048) (by omega)
    (by norm_num) (by omega)
  exact_mod_cast h

end leanSphincs.Quantum.Selection
