module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Occupancy of 1,024-subsets: the factorial arithmetic of the global digest load

Scalar arithmetic only, independent of any game or table. A load **exceeding** `G = 1024` at a
capacity cell contains a `G`-subset of labels with equal cells; an unordered witness costs
`C(D, G) / |Z|^(G - 1)` (`Load.avg_not_static_le'` at `m = G - 1`). Here:

* `two_pow_le_factorial_1024`: `2^8769 ≤ 1024!`, by kernel arithmetic;
* `choose_mul_factorial_le_pow`: `C(D, G) · G! ≤ D^G` (falling factorials);
* `occCost D = D^1024 / (1024! · 2^(512 · 1023))` (`E_occ`), monotone in `D`;
  `choose_le_occCost`: `C(D, 1024) / (2^512)^1023 ≤ occCost D`;
* `occCost_le`: for `D ≤ n 2^480` and `n ≤ 2^40`, `occCost D ≤ n 2^-105`, simplifying
  `D^1024 ≤ n 2^(520 · 1024 - 40)` before any power is evaluated; `occCost_le_two_pow`: at most
  `2^-65`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

/-- **`1024! ≥ 2^8769`**, checked by the kernel. -/
theorem two_pow_le_factorial_1024 : 2 ^ 8769 ≤ Nat.factorial 1024 := by
  decide +kernel

/-- **Unordered subsets pay the factorial**: `C(D, G) · G! ≤ D^G`. -/
theorem choose_mul_factorial_le_pow (D G : ℕ) : D.choose G * G.factorial ≤ D ^ G := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow D G

/-- **The occupancy cost** `E_occ = D^1024 / (1024! · 2^(512 · 1023))`. -/
noncomputable def occCost (D : ℕ) : ℝ≥0∞ :=
  (D : ℝ≥0∞) ^ 1024 * (((Nat.factorial 1024 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 523776)⁻¹

theorem occCost_mono {D D' : ℕ} (h : D ≤ D') : occCost D ≤ occCost D' := by
  unfold occCost
  gcongr

private theorem two_pow_mul_inv' (a b : ℕ) :
    (2 : ℝ≥0∞) ^ a * ((2 : ℝ≥0∞) ^ (a + b))⁻¹ = ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  have h0 : (2 : ℝ≥0∞) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have ht : (2 : ℝ≥0∞) ^ a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [pow_add, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ← mul_assoc, ENNReal.mul_inv_cancel h0 ht,
    one_mul]

/-- **The `1024`-subsets of `D` labels**: `C(D, 1024) / (2^512)^1023 ≤ occCost D`. -/
theorem choose_le_occCost (D : ℕ) :
    (D.choose 1024 : ℝ≥0∞) * (((2 : ℝ≥0∞) ^ 512) ^ 1023)⁻¹ ≤ occCost D := by
  have hf : ((Nat.factorial 1024 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hft : ((Nat.factorial 1024 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc : (D.choose 1024 : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 1024 / ((Nat.factorial 1024 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hf) (Or.inl hft)]
    exact_mod_cast choose_mul_factorial_le_pow D 1024
  have e : ((2 : ℝ≥0∞) ^ 512) ^ 1023 = (2 : ℝ≥0∞) ^ 523776 := by rw [← pow_mul]
  rw [e, occCost, ENNReal.mul_inv (Or.inl hf) (Or.inl hft), ← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_left hc _

/-- **At `D ≤ n 2^480` labels and `n ≤ 2^40` users**: `occCost D ≤ n 2^-105`. -/
theorem occCost_le {n D : ℕ} (hD : D ≤ n * 2 ^ 480) (hn : n ≤ 2 ^ 40) :
    occCost D ≤ n * ((2 : ℝ≥0∞) ^ 105)⁻¹ := by
  have hD' : (D : ℝ≥0∞) ≤ n * 2 ^ 480 := by exact_mod_cast hD
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  have hF : (2 : ℝ≥0∞) ^ 8769 ≤ ((Nat.factorial 1024 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast two_pow_le_factorial_1024
  have hpow : (n : ℝ≥0∞) ^ 1024 ≤ n * (2 ^ 40) ^ 1023 := by
    rw [show (n : ℝ≥0∞) ^ 1024 = n * n ^ 1023 from pow_succ' _ _]
    gcongr
  calc occCost D ≤ ((n : ℝ≥0∞) * 2 ^ 480) ^ 1024 * ((2 : ℝ≥0∞) ^ 8769 * 2 ^ 523776)⁻¹ := by
        unfold occCost
        gcongr
    _ = (n : ℝ≥0∞) ^ 1024 * ((2 : ℝ≥0∞) ^ 491520 * ((2 : ℝ≥0∞) ^ 532545)⁻¹) := by
        rw [mul_pow, ← pow_mul, ← pow_add, mul_assoc]
    _ ≤ (n * (2 ^ 40) ^ 1023) * ((2 : ℝ≥0∞) ^ 491520 * ((2 : ℝ≥0∞) ^ 532545)⁻¹) := by
        gcongr
    _ = n * ((2 : ℝ≥0∞) ^ 532440 * ((2 : ℝ≥0∞) ^ (532440 + 105))⁻¹) := by
        rw [← pow_mul, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ (40 * 1023)), ← pow_add]
    _ = n * ((2 : ℝ≥0∞) ^ 105)⁻¹ := by rw [two_pow_mul_inv']

/-- **At most `2^-65`** for `D ≤ n 2^480` and `n ≤ 2^40`. -/
theorem occCost_le_two_pow {n D : ℕ} (hD : D ≤ n * 2 ^ 480) (hn : n ≤ 2 ^ 40) :
    occCost D ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 40 := by exact_mod_cast hn
  calc occCost D ≤ n * ((2 : ℝ≥0∞) ^ 105)⁻¹ := occCost_le hD hn
    _ ≤ 2 ^ 40 * ((2 : ℝ≥0∞) ^ (40 + 65))⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 65)⁻¹ := two_pow_mul_inv' 40 65

end leanSphincs.QuantumGame.Multi.Qrpm

end
