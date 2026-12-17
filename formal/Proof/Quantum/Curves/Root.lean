module

public import Proof.Quantum.Stopped.GradesBudget
public import Proof.Quantum.Stopped.EventsCost

@[expose] public section

/-!
# Square roots of the staged ledger

Scalar arithmetic only; nothing here is a statement about a game.

* `amp l`: the **amplitude envelope** of a `Stopped.CostLedger`, the sum of its amplitude components and
  the square roots of its masses. `total_le_amp_sq`: `l.total ≤ (amp l)^2`, by subadditivity of the
  square root, `√(x² + e) ≤ x + √e` and `√(a + b) ≤ √a + √b` at each of the three stages.
* `priorBudget_le_div`: one integer inequality `4 T L (2^e)^2 ≤ a^2 2^160` bounds the prior-record
  amplitude `priorBudget s T L ≤ s a / 2^e`.
* `ennreal_num`: decides an inequality between closed-form finite `ℝ≥0∞` numerals by moving it to `ℝ`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Curves

open Stopped

theorem root_add_le (a b : ℝ≥0∞) : (a + b) ^ (2⁻¹ : ℝ) ≤ a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ) :=
  ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)

theorem root_sq_add_le (x e : ℝ≥0∞) : (x ^ 2 + e) ^ (2⁻¹ : ℝ) ≤ x + e ^ (2⁻¹ : ℝ) :=
  (root_add_le _ _).trans_eq (by rw [Grades.rpow_inv_two_sq])

theorem root_le_of_le_sq {x y : ℝ≥0∞} (h : x ≤ y ^ 2) : x ^ (2⁻¹ : ℝ) ≤ y :=
  (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq (Grades.rpow_inv_two_sq y)

theorem le_sq_of_root_le {x y : ℝ≥0∞} (h : x ^ (2⁻¹ : ℝ) ≤ y) : x ≤ y ^ 2 :=
  (Grades.sq_rpow_inv_two x).symm.le.trans (pow_le_pow_left' h 2)

/-- The square root of a power of four. -/
theorem root_inv_pow (k : ℕ) : ((2 : ℝ≥0∞) ^ (2 * k))⁻¹ ^ (2⁻¹ : ℝ) = (2 ^ k)⁻¹ := by
  rw [pow_mul', ENNReal.inv_pow, Grades.rpow_inv_two_sq]

/-- The amplitude envelope of a ledger: amplitudes added, masses through their square roots. -/
noncomputable def amp (l : CostLedger) : ℝ≥0∞ :=
  l.fresh + l.verifier + l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) + l.recorded ^ (2⁻¹ : ℝ) +
    l.program ^ (2⁻¹ : ℝ) + l.linear ^ (2⁻¹ : ℝ) + l.errors ^ (2⁻¹ : ℝ) + l.hidden + l.reads +
    l.scan + l.comparisons + l.bad ^ (2⁻¹ : ℝ)

theorem event_root_le (l : CostLedger) :
    l.event ^ (2⁻¹ : ℝ) ≤ l.fresh + l.verifier + (l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) +
      l.recorded ^ (2⁻¹ : ℝ) + l.program ^ (2⁻¹ : ℝ) + l.linear ^ (2⁻¹ : ℝ)) +
      l.errors ^ (2⁻¹ : ℝ) := by
  have hY : (l.selection + l.jump) ^ (2⁻¹ : ℝ) + l.recorded ^ (2⁻¹ : ℝ) ≤
      l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) + l.recorded ^ (2⁻¹ : ℝ) :=
    add_le_add_left (root_add_le _ _) _
  have hC : l.classical ^ (2⁻¹ : ℝ) ≤ l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) +
      l.recorded ^ (2⁻¹ : ℝ) + l.program ^ (2⁻¹ : ℝ) :=
    (root_sq_add_le _ _).trans (add_le_add_left hY _)
  have hX : (l.classical + l.linear) ^ (2⁻¹ : ℝ) ≤ l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) +
      l.recorded ^ (2⁻¹ : ℝ) + l.program ^ (2⁻¹ : ℝ) + l.linear ^ (2⁻¹ : ℝ) :=
    (root_add_le _ _).trans (add_le_add_left hC _)
  exact (root_sq_add_le _ _).trans (add_le_add_left (add_le_add_right hX _) _)

theorem total_root_le_amp (l : CostLedger) : l.total ^ (2⁻¹ : ℝ) ≤ amp l := by
  unfold CostLedger.total
  rw [Grades.rpow_inv_two_sq]
  calc _ ≤ (l.fresh + l.verifier + (l.selection ^ (2⁻¹ : ℝ) + l.jump ^ (2⁻¹ : ℝ) +
          l.recorded ^ (2⁻¹ : ℝ) + l.program ^ (2⁻¹ : ℝ) + l.linear ^ (2⁻¹ : ℝ)) +
          l.errors ^ (2⁻¹ : ℝ)) + l.hidden + l.reads + l.scan + l.comparisons +
          l.bad ^ (2⁻¹ : ℝ) := by
        gcongr
        exact event_root_le l
    _ = amp l := by unfold amp; ring

/-- **The amplitude envelope bounds the staged total.** -/
theorem total_le_amp_sq (l : CostLedger) : l.total ≤ amp l ^ 2 :=
  le_sq_of_root_le (total_root_le_amp l)

/-- One integer inequality bounds the prior-record amplitude. -/
theorem priorBudget_le_div {s T L a e : ℕ} (h : 4 * T * L * (2 ^ e) ^ 2 ≤ a ^ 2 * 2 ^ 160) :
    Grades.priorBudget s T L ≤ s * a / 2 ^ e := by
  unfold Grades.priorBudget Grades.priorRate
  have h' : 4 * ((T : ℝ≥0∞) * L / 2 ^ 160) ≤ ((a : ℝ≥0∞) / 2 ^ e) ^ 2 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat]
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 4 * (T * L) * (2 ^ e) ^ 2 ≤ a ^ 2 * 2 ^ 160 by
      rw [← mul_assoc]; exact h)
  calc _ ≤ (s : ℝ≥0∞) * ((a : ℝ≥0∞) / 2 ^ e) := by gcongr; exact root_le_of_le_sq h'
    _ = _ := (mul_div_assoc _ _ _).symm

/-- Move an inequality between finite closed-form `ℝ≥0∞` numerals to `ℝ` and decide it. -/
macro "ennreal_num" : tactic =>
  `(tactic| (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
             simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
               ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
               ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_zero, ENNReal.toReal_ofReal']
             norm_num))

end leanSphincs.QuantumGame.Curves
