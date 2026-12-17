module

public import Proof.Quantum.Curves.Root
public import Proof.Quantum.Bounds.Grid

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Certificate

open Stopped Curves

theorem dyad_le {n m e f : ℕ} : dyad n e ≤ dyad m f ↔ n * 2^f ≤ m * 2^e := by
  unfold dyad
  rw [ENNReal.div_le_iff (by positivity) (by finiteness), mul_comm _ ((2 : ℝ≥0∞)^e),
    ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
    mul_comm ((2 : ℝ≥0∞)^e)]
  norm_cast

theorem dyad_lt {n m e f : ℕ} : dyad n e < dyad m f ↔ n * 2^f < m * 2^e := by
  rw [← not_le, dyad_le, not_le]

theorem dyad_mono {n m : ℕ} (h : n ≤ m) (e : ℕ) : dyad n e ≤ dyad m e :=
  dyad_le.mpr (Nat.mul_le_mul_right _ h)

theorem dyad_sq (n e : ℕ) : dyad n e ^ 2 = dyad (n^2) (2*e) := by
  simp only [dyad, div_eq_mul_inv, mul_pow, Nat.cast_pow, ENNReal.inv_pow, pow_mul']

theorem dyad_add (n m e : ℕ) : dyad n e + dyad m e = dyad (n+m) e := by
  simp only [dyad, Nat.cast_add, div_eq_mul_inv, add_mul]

theorem dyad_mul (k n e : ℕ) : (k : ℝ≥0∞) * dyad n e = dyad (k*n) e := by
  rw [dyad, dyad, Nat.cast_mul, mul_div_assoc]

theorem sq_le_root {a b : ℝ≥0∞} (h : a^2 ≤ b) : a ≤ b ^ (2⁻¹ : ℝ) :=
  (Grades.rpow_inv_two_sq a).symm.le.trans (ENNReal.rpow_le_rpow h (by norm_num))

/-- Enclose a sum of two weighted radicals and a fixed offset. The work here is
entirely on integers; in particular the checker never evaluates a distribution. -/
def high (q u v b : ℕ) : ℕ := q * (Nat.sqrt u + 1) + (Nat.sqrt v + 1) + b

def low (q u v b : ℕ) : ℕ := q * Nat.sqrt u + Nat.sqrt v + b

theorem radical (u e : ℕ) :
    dyad (Nat.sqrt u) e ≤ (dyad u (2*e)) ^ (2⁻¹ : ℝ) ∧
    (dyad u (2*e)) ^ (2⁻¹ : ℝ) ≤ dyad (Nat.sqrt u + 1) e := by
  constructor
  · apply sq_le_root
    rw [dyad_sq]
    rw [pow_two]
    exact dyad_mono (Nat.sqrt_le u) _
  · apply root_le_of_le_sq
    rw [dyad_sq]
    rw [pow_two]
    exact dyad_mono (Nat.lt_succ_sqrt u).le _

theorem products (P a e : ℕ) : (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * dyad a e =
    (dyad (P*a^2) (2*e)) ^ (2⁻¹ : ℝ) := by
  rw [← dyad_mul, ← dyad_sq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    Grades.rpow_inv_two_sq]

end leanSphincs.QuantumGame.Parallel.Certificate
