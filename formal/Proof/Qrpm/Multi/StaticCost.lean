module

public import Proof.Qrpm.Multi.Arithmetic
public import Proof.Quantum.StaticWave.WotsExposed
public import Proof.Qrpm.Assembly.VerifiedSurrogate

@[expose] public section

/-!
# Static truncation, change of variables and projection costs

Scalar arithmetic only. The probability charges of §§3.2 and 4, unrounded, as functions of the
actual counts, and their simplifications in the useful range `n ≤ 2^40`:

* `maskCost R = R² (2^-1088 + 2^-511)`: the one global patch of `R` structural rows;
  `maskCost_le`: at most `n 2^-342` for `R ≤ n 2^64`; `maskCost_le_abs`: at most `2^-302` for
  `R ≤ 2^104`.
* `staticCost p n R = n (w + v + 2^-79 + 2^-240) + maskCost R` (`E_static`), with the WOTS loss
  `w = qrpmWotsLoss p` (including `2^-440`), the window loss `v = windowLoss p` and the
  regularity allowance; `staticCost_le`: at most `n 2^-78`.
* `disabledCost n S = n 2^-68 + S² 2^-1087 + S³ 2^-1024` (`E_dis`) for `S` one-block candidate
  labels; `disabledCost_le`: at most `n 2^-67` for `S ≤ n 2^221`.
* `projectionCost p n S = disabledCost n S + n publicLoss p` (`E_proj`); `projectionCost_le`:
  at most `n 2^-66`.

Every charge is monotone in its counts (`*_mono`), so a bound on the actual index sets transfers.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves StaticWave StaticWave.Wots
open _root_.leanSphincs.QuantumGame.Qrpm.Load (publicLoss)
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 1200
set_option maxRecDepth 20000

/-- `E_mask = R² (2^-1088 + 2^-511)`. -/
def maskCost (R : ℕ) : ℝ≥0∞ := (R : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)

/-- `E_static = n (w + v + 2^-79 + 2^-240) + E_mask`. -/
def staticCost (p : Profile) (n R : ℕ) : ℝ≥0∞ :=
  n * (qrpmWotsLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹) +
    maskCost R

/-- `E_dis = n 2^-68 + S² 2^-1087 + S³ 2^-1024`: per-user scalar uniqueness, global middle-rate
injection of the candidate family and its masked capacity load at most two. -/
def disabledCost (n S : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (S : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
    (S : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ 1024)⁻¹

/-- `E_proj = E_dis + n publicLoss`. -/
def projectionCost (p : Profile) (n S : ℕ) : ℝ≥0∞ := disabledCost n S + n * publicLoss p

/-! ## Monotonicity -/

theorem maskCost_mono {R R' : ℕ} (h : R ≤ R') : maskCost R ≤ maskCost R' := by
  unfold maskCost; gcongr

theorem staticCost_mono (p : Profile) {n n' R R' : ℕ} (hn : n ≤ n') (hR : R ≤ R') :
    staticCost p n R ≤ staticCost p n' R' := by
  unfold staticCost
  gcongr
  exact maskCost_mono hR

theorem disabledCost_mono {n n' S S' : ℕ} (hn : n ≤ n') (hS : S ≤ S') :
    disabledCost n S ≤ disabledCost n' S' := by
  unfold disabledCost; gcongr

theorem projectionCost_mono (p : Profile) {n n' S S' : ℕ} (hn : n ≤ n') (hS : S ≤ S') :
    projectionCost p n S ≤ projectionCost p n' S' := by
  unfold projectionCost
  gcongr
  exact disabledCost_mono hn hS

/-! ## Simplifications -/

theorem maskCost_le {R n : ℕ} (hR : R ≤ n * 2 ^ 64) (hn : n ≤ 2 ^ 40) :
    maskCost R ≤ n * ((2 : ℝ≥0∞) ^ 342)⁻¹ := by
  unfold maskCost
  calc _ ≤ ((n : ℝ≥0∞) * 2 ^ (40 + 2 * 64)) *
        (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹) := by
        gcongr; exact cast_sq_le_users hR hn
    _ = n * (2 ^ 168 * (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹)) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- **The global patch**: `E_mask ≤ 2^-302` for `R ≤ 2^104`, i.e. `R² ≤ 2^208`. -/
theorem maskCost_le_abs {R : ℕ} (hR : R ≤ 2 ^ 104) : maskCost R ≤ ((2 : ℝ≥0∞) ^ 302)⁻¹ := by
  have h : (R : ℝ≥0∞) ≤ 2 ^ 104 := by exact_mod_cast hR
  unfold maskCost
  calc _ ≤ ((2 : ℝ≥0∞) ^ 104) ^ 2 * (((2 : ℝ≥0∞) ^ 1088)⁻¹ + ((2 : ℝ≥0∞) ^ 511)⁻¹) := by
        gcongr
    _ ≤ _ := by ennreal_num

/-- **`E_static ≤ n 2^-78`.** -/
theorem staticCost_le (p : Profile) {n R : ℕ} (hR : R ≤ n * 2 ^ 64) (hn : n ≤ 2 ^ 40) :
    staticCost p n R ≤ n * ((2 : ℝ≥0∞) ^ 78)⁻¹ := by
  unfold staticCost
  calc _ ≤ n * (qrpmWotsLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹) +
        n * ((2 : ℝ≥0∞) ^ 342)⁻¹ := by gcongr; exact maskCost_le hR hn
    _ = n * (qrpmWotsLoss p + windowLoss p + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ +
        ((2 : ℝ≥0∞) ^ 342)⁻¹) := by ring
    _ ≤ _ := by
        gcongr
        cases p <;> simp only [qrpmWotsLoss, windowLoss] <;> ennreal_num

/-- **`E_dis ≤ n 2^-67`** for `S ≤ n 2^221` labels at `n ≤ 2^40`. -/
theorem disabledCost_le {S n : ℕ} (hS : S ≤ n * 2 ^ 221) (hn : n ≤ 2 ^ 40) :
    disabledCost n S ≤ n * ((2 : ℝ≥0∞) ^ 67)⁻¹ := by
  have hs : (S : ℝ≥0∞) ≤ n * 2 ^ 221 := cast_le_users hS
  have ha : (S : ℝ≥0∞) ≤ 2 ^ 261 := cast_le_abs hS hn
  have h2 : (S : ℝ≥0∞) ^ 2 ≤ n * 2 ^ (221 + 261) :=
    calc (S : ℝ≥0∞) ^ 2 = S * S := sq _
      _ ≤ (n * 2 ^ 221) * 2 ^ 261 := by gcongr
      _ = _ := by rw [pow_add, mul_assoc]
  have h3 : (S : ℝ≥0∞) ^ 3 ≤ n * 2 ^ (221 + 261 * 2) :=
    calc (S : ℝ≥0∞) ^ 3 = S * (S * S) := by ring
      _ ≤ (n * 2 ^ 221) * (2 ^ 261 * 2 ^ 261) := by gcongr
      _ = _ := by rw [pow_add, pow_mul, sq, mul_assoc]
  unfold disabledCost
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + n * 2 ^ (221 + 261) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        n * 2 ^ (221 + 261 * 2) * ((2 : ℝ≥0∞) ^ 1024)⁻¹ := by gcongr
    _ = n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + 2 ^ (221 + 261) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        2 ^ (221 + 261 * 2) * ((2 : ℝ≥0∞) ^ 1024)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- **`E_proj ≤ n 2^-66`.** -/
theorem projectionCost_le (p : Profile) {S n : ℕ} (hS : S ≤ n * 2 ^ 221) (hn : n ≤ 2 ^ 40) :
    projectionCost p n S ≤ n * ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
  unfold projectionCost
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 67)⁻¹ + n * publicLoss p := by
        gcongr; exact disabledCost_le hS hn
    _ = n * (((2 : ℝ≥0∞) ^ 67)⁻¹ + publicLoss p) := by ring
    _ ≤ _ := by
        gcongr
        cases p <;> simp only [publicLoss] <;> ennreal_num

end
end leanSphincs.QuantumGame.Multi.Qrpm
