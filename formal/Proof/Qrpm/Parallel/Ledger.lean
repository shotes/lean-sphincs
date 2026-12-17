module

public import Proof.Qrpm.Parallel.Arithmetic
public import Proof.Qrpm.Parallel.Curve
public import Proof.Qrpm.Assembly.GraphCost
public import Proof.Qrpm.Assembly.VerifiedSurrogate

@[expose] public section

/-!
# The complete square-root ledger, before rounding

Scalar arithmetic only. `u = 2^-160`, `W = P q`, `x = q √P / 2^80`, `Kp = graphReads p`,
`s = p.limit`, `L = Stopped.limit p` and `S = √((108 W + 18 Kp + 38 s) L u)` (`scanAmp`).
The rows of `ledger` are, in order:

| source | amplitude |
|---|---|
| `Book` sector and terminal | `6 q √P √(6 (u + price + 2^-168)) + 2^-33` |
| `ShadowAggregate` unusable sectors | `√(2^-61 + 2^-1856)` |
| terminal contact | `√((6 W + Kp) u) + S` |
| compressed-to-pruned `WindowCut` | `S + 2^-46` |
| grouped `SingleBound` | `12 x + √(Kp u)` |
| `Projection` / `VerifiedSurrogate` | `√(2^-68 + publicLoss p)` |
| `Verified` / `StaticWave` | `√(2^-358 + 2^-79 + 2^-240 + qrpmWotsLoss p + windowLoss p)` |
| two original-permutation comparisons | `(8 q √P + 2^34) / 2^128` |

`ledger_le`: the sum is at most `√(raw p P q)`, for all naturals `P`, `q`. The leading
coefficient uses `12 + 6 √(6 (1 + ρ + 2^-8)) + 8/2^48 ≤ a`, the work coefficient
`√6 + 2 √108 ≤ 24` with `L ≥ 1`, and the fixed terms, including `2 √(Kp u)` and
`2 √((18 Kp + 38 s) L u)`, sum below `2^-28`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec Stopped Curves StaticWave
open _root_.leanSphincs.QuantumGame.Qrpm.GraphCost (graphReads graphReads_add_le)
open _root_.leanSphincs.QuantumGame.Qrpm.Load (publicLoss)
open StaticWave.Wots (qrpmWotsLoss)
open scoped ENNReal

noncomputable section

/-- `S = √((108 W + 18 Kp + 38 s) L u)`, one physical scan comparison. -/
def scanAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((((108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p : ℕ) : ℝ≥0∞) *
    ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `Book` sector and terminal: `6 q √P √(6 (u + price + 2^-168)) + 2^-33`. -/
def bookRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  6 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * portRate p + ((2 : ℝ≥0∞) ^ 33)⁻¹

/-- `ShadowAggregate` unusable sectors: `√(2^-61 + 2^-1856)`. -/
def unusableRow : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 61)⁻¹ + ((2 : ℝ≥0∞) ^ 1856)⁻¹) ^ (2⁻¹ : ℝ)

/-- Terminal contact via `ShadowGentle`: `√((6 W + Kp) u) + S`. -/
def contactRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((6 * ((P * q : ℕ) : ℝ≥0∞) + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) + scanAmp p P q

/-- Compressed-to-pruned `WindowCut`: `S + 2^-46`. -/
def windowRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  scanAmp p P q + ((2 : ℝ≥0∞) ^ 46)⁻¹

/-- Grouped `SingleBound`: `12 x + √(Kp u)`. -/
def groupedRow (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  12 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80 +
    ((graphReads p : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `Projection` / `VerifiedSurrogate`: `√(2^-68 + publicLoss p)`. -/
def projectionRow (p : Profile) : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 68)⁻¹ + publicLoss p) ^ (2⁻¹ : ℝ)

/-- `Verified` / `StaticWave/Reduce`: `√(2^-358 + 2^-79 + 2^-240 + qrpmWotsLoss p + windowLoss p)`. -/
def staticRow (p : Profile) : ℝ≥0∞ :=
  (((2 : ℝ≥0∞) ^ 358)⁻¹ + ((2 : ℝ≥0∞) ^ 79)⁻¹ + ((2 : ℝ≥0∞) ^ 240)⁻¹ + qrpmWotsLoss p +
    windowLoss p) ^ (2⁻¹ : ℝ)

/-- The two original-permutation comparisons: `(8 q √P + 2^34) / 2^128`. -/
def comparisonRow (P q : ℕ) : ℝ≥0∞ :=
  (8 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) + 2 ^ 34) / 2 ^ 128

/-- **The §7.2 square-root ledger.** -/
def ledger (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  bookRow p P q + unusableRow + contactRow p P q + windowRow p P q + groupedRow p P q +
    projectionRow p + staticRow p + comparisonRow P q

/-! ### Row estimates -/

/-- `√(W L u)`, the work amplitude of `raw` without its coefficient `24`. -/
def workAmp (p : Profile) (P q : ℕ) : ℝ≥0∞ :=
  ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `x = q √P / 2^80`. -/
def depthAmp (P q : ℕ) : ℝ≥0∞ := q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2 ^ 80

/-- The fixed amplitude of one scan, `√(2^53 L u)` rounded up to a power of two. -/
def scanFloor : Profile → ℝ≥0∞
  | .standard => (2 ^ 43)⁻¹
  | .automated => (2 ^ 53)⁻¹

/-- `√(qrpmWotsLoss p)`, its two summands each rounded up to a power of two. -/
def wotsRoot : Profile → ℝ≥0∞
  | .standard => (2 ^ 173)⁻¹ + (2 ^ 220)⁻¹
  | .automated => (2 ^ 168)⁻¹ + (2 ^ 220)⁻¹

theorem one_le_stoppedLimit (p : Profile) : 1 ≤ limit p := by
  cases p <;> decide

private theorem two_pow_160 : (2 : ℝ≥0∞) ^ 160 = (2 ^ 80) ^ 2 := by
  rw [← pow_mul]

/-- `2^-a ≤ (2^-b)^2` for `2 b ≤ a`, without evaluating either power. -/
private theorem inv_two_pow_le_sq {a b : ℕ} (h : 2 * b ≤ a) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ ≤ ((2 : ℝ≥0∞) ^ b)⁻¹ ^ 2 := by
  rw [← ENNReal.inv_pow, ← pow_mul, Nat.mul_comm]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ one_le_two h)

/-- `√(c · n u) = √c · √(n u)`. -/
private theorem root_mul (c y : ℝ≥0∞) :
    (c * y) ^ (2⁻¹ : ℝ) = c ^ (2⁻¹ : ℝ) * y ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

theorem raw_eq_amp (p : Profile) (P q : ℕ) :
    raw p P q = (coeff p * depthAmp P q + 24 * workAmp p P q + (2 ^ floorExp p)⁻¹) ^ 2 := by
  have h₁ : (P : ℝ≥0∞) * (coeff p : ℝ≥0∞) ^ 2 / 2 ^ 160 =
      ((P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * coeff p / 2 ^ 80) ^ 2 := by
    rw [two_pow_160]
    simp only [div_eq_mul_inv, mul_pow, Grades.sq_rpow_inv_two, ENNReal.inv_pow]
  have h₂ : (((P * q * limit p * 24 ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 160) =
      24 ^ 2 * ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by
    simp only [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv]
    push_cast
    ring
  unfold raw depthAmp workAmp
  rw [h₁, Grades.rpow_inv_two_sq, h₂, root_mul, Grades.rpow_inv_two_sq]
  simp only [div_eq_mul_inv]
  ring

/-- `√(Kp u) ≤ 2^-56`. -/
theorem reads_root_le (p : Profile) :
    ((graphReads p : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤ ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  have h : (graphReads p : ℝ≥0∞) ≤ 2 ^ 48 := by
    exact_mod_cast (Nat.le_add_right _ 38).trans (graphReads_add_le p)
  refine root_le_of_le_sq ((mul_le_mul_left h _).trans ?_)
  · ennreal_num

theorem book_le (p : Profile) (P q : ℕ) :
    bookRow p P q ≤ 6 * rateCoeff p * depthAmp P q + ((2 : ℝ≥0∞) ^ 33)⁻¹ := by
  unfold bookRow depthAmp
  gcongr ?_ + _
  calc _ ≤ 6 * q * (P : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (rateCoeff p / 2 ^ 80) := by
        gcongr; exact portRate_le p
    _ = _ := by simp only [div_eq_mul_inv]; ring

theorem unusable_le : unusableRow ≤ ((2 : ℝ≥0∞) ^ 30)⁻¹ := by
  refine root_le_of_le_sq ?_
  calc _ ≤ ((2 : ℝ≥0∞) ^ 61)⁻¹ + ((2 : ℝ≥0∞) ^ 61)⁻¹ := by
        gcongr <;> norm_num
    _ ≤ _ := by ennreal_num

/-- `√(6 W u) ≤ √6 · √(W L u)` as `L ≥ 1`. -/
theorem contact_root_le (p : Profile) (P q : ℕ) :
    ((6 * ((P * q : ℕ) : ℝ≥0∞) + graphReads p) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) ≤
      49 / 20 * workAmp p P q + ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  rw [add_mul]
  refine (root_add_le _ _).trans (add_le_add ?_ (reads_root_le p))
  have hW : ((P * q : ℕ) : ℝ≥0∞) ≤ (((P * q) * limit p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (one_le_stoppedLimit p)
  calc _ ≤ (6 * ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ = (6 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * workAmp p P q := root_mul _ _
    _ ≤ _ := by gcongr; exact root_le_of_le_sq (by ennreal_num)

/-- `S ≤ √108 · √(W L u) + √(2^53 L u)`, using `18 Kp + 38 s ≤ 2^53`. -/
theorem scan_le (p : Profile) (P q : ℕ) :
    scanAmp p P q ≤ 10393 / 1000 * workAmp p P q + scanFloor p := by
  have hK := graphReads_add_le p
  have hs := profileLimit_le p
  have hc : 18 * graphReads p + 38 * p.limit ≤ 2 ^ 53 := by omega
  have hn : (((108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p : ℕ) : ℝ≥0∞) ≤
      108 * (((P * q) * limit p : ℕ) : ℝ≥0∞) + ((2 ^ 53 * limit p : ℕ) : ℝ≥0∞) := by
    have : (108 * (P * q) + 18 * graphReads p + 38 * p.limit) * limit p ≤
        108 * ((P * q) * limit p) + 2 ^ 53 * limit p := by
      rw [add_assoc, add_mul, mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
    exact_mod_cast this
  unfold scanAmp
  calc _ ≤ ((108 * (((P * q) * limit p : ℕ) : ℝ≥0∞) + ((2 ^ 53 * limit p : ℕ) : ℝ≥0∞)) *
          ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
    _ ≤ (108 * ((((P * q) * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          (((2 ^ 53 * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by
        rw [add_mul, mul_assoc]; exact root_add_le _ _
    _ ≤ _ := by
        rw [root_mul]
        refine add_le_add (mul_le_mul' (root_le_of_le_sq (by ennreal_num)) le_rfl)
          (root_le_of_le_sq ?_)
        cases p <;> simp only [limit, scanFloor] <;> push_cast <;> ennreal_num

theorem grouped_le (p : Profile) (P q : ℕ) :
    groupedRow p P q ≤ 12 * depthAmp P q + ((2 : ℝ≥0∞) ^ 56)⁻¹ := by
  unfold groupedRow depthAmp
  refine add_le_add (le_of_eq ?_) (reads_root_le p)
  simp only [div_eq_mul_inv]; ring

theorem projection_le (p : Profile) : projectionRow p ≤ ((2 : ℝ≥0∞) ^ 34)⁻¹ + (2 ^ 70)⁻¹ := by
  refine (root_add_le _ _).trans (add_le_add (root_le_of_le_sq ?_) (root_le_of_le_sq ?_))
  · ennreal_num
  · cases p <;> simp only [publicLoss] <;> ennreal_num

theorem static_le (p : Profile) :
    staticRow p ≤ ((2 : ℝ≥0∞) ^ 179)⁻¹ + (2 ^ 39)⁻¹ + (2 ^ 120)⁻¹ + wotsRoot p + (2 ^ 200)⁻¹ := by
  refine (root_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (root_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (root_add_le _ _).trans (add_le_add ?_ (root_le_of_le_sq ?_))
      · exact (root_add_le _ _).trans
          (add_le_add (root_inv_pow 179).le (root_le_of_le_sq (by ennreal_num)))
      · ennreal_num
    · cases p <;> simp only [qrpmWotsLoss, wotsRoot] <;>
        exact (root_add_le _ _).trans (add_le_add (root_le_of_le_sq (inv_two_pow_le_sq (by norm_num)))
          (root_le_of_le_sq (inv_two_pow_le_sq (by norm_num))))
  · refine root_le_of_le_sq ?_
    cases p <;> simp only [windowLoss]
    · exact inv_two_pow_le_sq (by norm_num)
    · exact zero_le

theorem comparison_eq (P q : ℕ) :
    comparisonRow P q = 8 / 2 ^ 48 * depthAmp P q + ((2 : ℝ≥0∞) ^ 94)⁻¹ := by
  have h₁ : (2 : ℝ≥0∞) ^ 128 = 2 ^ 48 * 2 ^ 80 := by rw [← pow_add]
  have h₂ : (2 : ℝ≥0∞) ^ 128 = 2 ^ 34 * 2 ^ 94 := by rw [← pow_add]
  have h₃ : ((2 : ℝ≥0∞) ^ 34) * (2 ^ 34)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  unfold comparisonRow depthAmp
  rw [ENNReal.add_div]
  congr 1
  · rw [h₁, div_eq_mul_inv, ENNReal.mul_inv (by left; positivity) (by left; finiteness)]
    simp only [div_eq_mul_inv]; ring
  · rw [h₂, div_eq_mul_inv, ENNReal.mul_inv (by left; positivity) (by left; finiteness),
      ← mul_assoc, h₃, one_mul]

/-- **The §7.2 ledger is at most the curve's amplitude**, for all widths and depths. -/
theorem ledger_le_amp (p : Profile) (P q : ℕ) :
    ledger p P q ≤ coeff p * depthAmp P q + 24 * workAmp p P q + (2 ^ floorExp p)⁻¹ := by
  have hS := scan_le p P q
  unfold ledger contactRow windowRow
  rw [comparison_eq]
  calc _ ≤ (6 * rateCoeff p * depthAmp P q + ((2 : ℝ≥0∞) ^ 33)⁻¹) + (2 ^ 30)⁻¹ +
        ((49 / 20 * workAmp p P q + (2 ^ 56)⁻¹) + (10393 / 1000 * workAmp p P q + scanFloor p)) +
        ((10393 / 1000 * workAmp p P q + scanFloor p) + (2 ^ 46)⁻¹) +
        (12 * depthAmp P q + (2 ^ 56)⁻¹) + ((2 ^ 34)⁻¹ + (2 ^ 70)⁻¹) +
        ((2 ^ 179)⁻¹ + (2 ^ 39)⁻¹ + (2 ^ 120)⁻¹ + wotsRoot p + (2 ^ 200)⁻¹) +
        (8 / 2 ^ 48 * depthAmp P q + (2 ^ 94)⁻¹) := by
        gcongr
        exacts [book_le p P q, unusable_le, contact_root_le p P q, grouped_le p P q,
          projection_le p, static_le p]
    _ = (6 * rateCoeff p + 12 + 8 / 2 ^ 48) * depthAmp P q +
        (49 / 20 + 2 * (10393 / 1000)) * workAmp p P q +
        (((2 : ℝ≥0∞) ^ 33)⁻¹ + (2 ^ 30)⁻¹ + 2 * (2 ^ 56)⁻¹ + 2 * scanFloor p + (2 ^ 46)⁻¹ +
          (2 ^ 34)⁻¹ + (2 ^ 70)⁻¹ + (2 ^ 179)⁻¹ + (2 ^ 39)⁻¹ + (2 ^ 120)⁻¹ + wotsRoot p +
          (2 ^ 200)⁻¹ + (2 ^ 94)⁻¹) := by ring
    _ ≤ _ := by
        gcongr ?_ * _ + ?_ * _ + ?_
        · cases p <;> simp only [rateCoeff, coeff] <;> push_cast <;> ennreal_num
        · ennreal_num
        · cases p <;> simp only [scanFloor, wotsRoot, floorExp] <;> ennreal_num

/-- **§7.2: the square-root ledger is at most `√(raw p P q)`.** -/
theorem ledger_le (p : Profile) (P q : ℕ) : ledger p P q ≤ raw p P q ^ (2⁻¹ : ℝ) := by
  rw [raw_eq_amp, Grades.rpow_inv_two_sq]
  exact ledger_le_amp p P q

/-- The squared form: any win whose root is at most the ledger is at most `raw`. -/
theorem ledger_sq_le (p : Profile) (P q : ℕ) : ledger p P q ^ 2 ≤ raw p P q := by
  rw [raw_eq_amp]
  exact pow_le_pow_left' (ledger_le_amp p P q) 2

end
end leanSphincs.QuantumGame.Parallel.Qrpm
