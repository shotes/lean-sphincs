module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-point powers with certified rounding

A natural number `b` stands for the real `b / 2 ^ P`. `powLo P F b n` and `powHi P F b n` compute
`(b / 2 ^ P) ^ n` by repeated squaring on `P`-bit fixed point numbers, rounding every product down,
respectively up. With fuel `F` large enough (`n < 2 ^ F`) they bracket the true power
(`powLo_le`, `le_powHi`). All operations are kernel-accelerated `Nat` arithmetic.
-/

namespace leanSphincs.Quantum.Certificate

/-- `(b / 2^P)^n · 2^P`, rounded down at every product; recursion on the fuel `F`. -/
def powLo (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 2 ^ P
  | f + 1, b, n =>
    let a := powLo P f (b * b / 2 ^ P) (n / 2)
    if n % 2 = 1 then a * b / 2 ^ P else a

/-- `(b / 2^P)^n · 2^P`, rounded up at every product; recursion on the fuel `F`. -/
def powHi (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 2 ^ P
  | f + 1, b, n =>
    let a := powHi P f ((b * b + (2 ^ P - 1)) / 2 ^ P) (n / 2)
    if n % 2 = 1 then (a * b + (2 ^ P - 1)) / 2 ^ P else a

theorem cast_div_two_pow_le (m P : ℕ) : ((m / 2 ^ P : ℕ) : ℝ) ≤ (m : ℝ) / 2 ^ P := by
  have h := Nat.cast_div_le (α := ℝ) (m := m) (n := 2 ^ P)
  simpa using h

theorem le_cast_ceil_div_two_pow (t P : ℕ) :
    (t : ℝ) / 2 ^ P ≤ (((t + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℝ) := by
  have hd : 0 < 2 ^ P := Nat.two_pow_pos P
  have h1 := Nat.div_add_mod (t + (2 ^ P - 1)) (2 ^ P)
  have h2 := Nat.mod_lt (t + (2 ^ P - 1)) hd
  have key : t ≤ (t + (2 ^ P - 1)) / 2 ^ P * 2 ^ P := by
    rw [Nat.mul_comm]
    generalize 2 ^ P * ((t + (2 ^ P - 1)) / 2 ^ P) = s at h1 ⊢
    generalize (t + (2 ^ P - 1)) % 2 ^ P = r at h1 h2
    generalize 2 ^ P = d at hd h1 h2
    omega
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast key

theorem two_pow_parity {x : ℝ} {n : ℕ} :
    x ^ n = x ^ (2 * (n / 2)) * x ^ (n % 2) := by
  rw [← pow_add, Nat.div_add_mod]

theorem powLo_le (P : ℕ) : ∀ (f b n : ℕ), n < 2 ^ f →
    (powLo P f b n : ℝ) ≤ ((b : ℝ) / 2 ^ P) ^ n * 2 ^ P
  | 0, b, n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    simp [powLo]
  | f + 1, b, n, hn => by
    have hD : (0 : ℝ) < 2 ^ P := by positivity
    have hsq : ((b * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ ((b : ℝ) / 2 ^ P) ^ 2 := by
      calc ((b * b / 2 ^ P : ℕ) : ℝ) / 2 ^ P ≤ ((b * b : ℕ) : ℝ) / 2 ^ P / 2 ^ P :=
            div_le_div_of_nonneg_right (cast_div_two_pow_le _ _) hD.le
        _ = _ := by push_cast; ring
    have ih := powLo_le P f (b * b / 2 ^ P) (n / 2) (by rw [pow_succ] at hn; omega)
    have hA : (powLo P f (b * b / 2 ^ P) (n / 2) : ℝ) ≤
        ((b : ℝ) / 2 ^ P) ^ (2 * (n / 2)) * 2 ^ P := by
      refine ih.trans (mul_le_mul_of_nonneg_right ?_ hD.le)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq _
    have hpar := two_pow_parity (x := (b : ℝ) / 2 ^ P) (n := n)
    simp only [powLo]
    split_ifs with h
    · rw [h, pow_one] at hpar
      rw [hpar]
      calc _ ≤ ((powLo P f (b * b / 2 ^ P) (n / 2) * b : ℕ) : ℝ) / 2 ^ P :=
            cast_div_two_pow_le _ _
        _ ≤ (((b : ℝ) / 2 ^ P) ^ (2 * (n / 2)) * 2 ^ P) * b / 2 ^ P := by
            push_cast
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA (by positivity)) hD.le
        _ = _ := by field_simp
    · rw [show n % 2 = 0 by omega, pow_zero, mul_one] at hpar
      rw [hpar]
      exact hA

theorem le_powHi (P : ℕ) : ∀ (f b n : ℕ), n < 2 ^ f →
    ((b : ℝ) / 2 ^ P) ^ n * 2 ^ P ≤ (powHi P f b n : ℝ)
  | 0, b, n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    simp [powHi]
  | f + 1, b, n, hn => by
    have hD : (0 : ℝ) < 2 ^ P := by positivity
    have hsq : ((b : ℝ) / 2 ^ P) ^ 2 ≤
        (((b * b + (2 ^ P - 1)) / 2 ^ P : ℕ) : ℝ) / 2 ^ P := by
      calc ((b : ℝ) / 2 ^ P) ^ 2 = ((b * b : ℕ) : ℝ) / 2 ^ P / 2 ^ P := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right (le_cast_ceil_div_two_pow _ _) hD.le
    have ih := le_powHi P f ((b * b + (2 ^ P - 1)) / 2 ^ P) (n / 2)
      (by rw [pow_succ] at hn; omega)
    have hA : ((b : ℝ) / 2 ^ P) ^ (2 * (n / 2)) * 2 ^ P ≤
        (powHi P f ((b * b + (2 ^ P - 1)) / 2 ^ P) (n / 2) : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ hD.le).trans ih
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq _
    have hpar := two_pow_parity (x := (b : ℝ) / 2 ^ P) (n := n)
    simp only [powHi]
    split_ifs with h
    · rw [h, pow_one] at hpar
      rw [hpar]
      calc _ = (((b : ℝ) / 2 ^ P) ^ (2 * (n / 2)) * 2 ^ P) * b / 2 ^ P := by field_simp
        _ ≤ ((powHi P f ((b * b + (2 ^ P - 1)) / 2 ^ P) (n / 2) * b : ℕ) : ℝ) / 2 ^ P := by
            push_cast
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA (by positivity)) hD.le
        _ ≤ _ := le_cast_ceil_div_two_pow _ _
    · rw [show n % 2 = 0 by omega, pow_zero, mul_one] at hpar
      rw [hpar]
      exact hA

end leanSphincs.Quantum.Certificate

end
