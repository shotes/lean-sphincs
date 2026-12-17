module

public import Proof.Qrpm.Multi.StaticCost
public import Proof.Qrpm.Multi.LoadFactorial

@[expose] public section

/-!
# The physical cut and the joint sector floors

Scalar arithmetic only. The probability charges of §§5 and 7, unrounded, as functions of the
actual counts (`R` structural rows, `N` static trials, `D` digest labels, `S` one-block candidate
labels), and their simplifications at `0 < n ≤ 2^40`, `R ≤ n 2^64`, `N ≤ n 2^50`, `D ≤ n 2^480`,
`S ≤ n 2^221`:

* `hwCeiling n R = n 2^-68 + R² 2^-1088 + n 2^480 R 2^-1088 + n 2^640 R² (2^-1024 + 5 · 2^-1087)`
  (`E_hw`: digest apartness and joint structural injection, a digest entering rate hitting a
  structural one, the same-request pairs at the actual roots); `hwCeiling_le`: at most
  `n (2^-68 + 2^-175)`.
* `cutCeiling n R D = n 2^-92 + E_hw + D² 2^-1087 + occCost D` (`E_cut`: local loads, global
  middle-rate injection and the global capacity load `G = 1024`); `cutCeiling_le`: at most
  `n 2^-66`.
* `sepCeiling I = I² 2^-1087 + (I + 1)² 2^-512 + (I (I + 1))² 2^-1087` (`E_sep`, `I = R + N`);
  `sepCeiling_le`: at most `2^-301` for `I ≤ 2^105`.
* `bookCost p n R N D S = n (2^-62 + 2^-140) + 2^-1856 + (R² + R N) 2^-1088 + E_sep (R + N)
  + N D 2^-1087 + G N L u + E_cut + E_dis` (`E_book`); `bookCost_le`: at most `n 2^-60`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `E_hw = n 2^-68 + R² 2^-1088 + n 2^480 R 2^-1088 + n 2^640 R² (2^-1024 + 5 · 2^-1087)`. -/
def hwCeiling (n R : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (R : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
    n * 2 ^ 480 * R * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
    n * 2 ^ 640 * (R : ℝ≥0∞) ^ 2 * (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹)

/-- `E_cut = n 2^-92 + E_hw + D² 2^-1087 + occCost D`. -/
def cutCeiling (n R D : ℕ) : ℝ≥0∞ :=
  n * ((2 : ℝ≥0∞) ^ 92)⁻¹ + hwCeiling n R + (D : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + occCost D

/-- `E_sep = I² 2^-1087 + (I + 1)² 2^-512 + (I (I + 1))² 2^-1087`. -/
def sepCeiling (I : ℕ) : ℝ≥0∞ :=
  (I : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((I : ℝ≥0∞) + 1) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
    ((I : ℝ≥0∞) * (I + 1)) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹

/-- `E_book = n (2^-62 + 2^-140) + 2^-1856 + (R² + R N) 2^-1088 + E_sep (R + N) + N D 2^-1087
+ G N L u + E_cut + E_dis`, `G = 1024`. -/
def bookCost (p : Profile) (n R N D S : ℕ) : ℝ≥0∞ :=
  n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) + ((2 : ℝ≥0∞) ^ 1856)⁻¹ +
    ((R : ℝ≥0∞) ^ 2 + R * N) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ + sepCeiling (R + N) +
    (N : ℝ≥0∞) * D * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + 1024 * N * limit p * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
    cutCeiling n R D + disabledCost n S

/-! ## Monotonicity -/

theorem hwCeiling_mono {n n' R R' : ℕ} (hn : n ≤ n') (hR : R ≤ R') :
    hwCeiling n R ≤ hwCeiling n' R' := by
  unfold hwCeiling; gcongr

theorem cutCeiling_mono {n n' R R' D D' : ℕ} (hn : n ≤ n') (hR : R ≤ R') (hD : D ≤ D') :
    cutCeiling n R D ≤ cutCeiling n' R' D' := by
  unfold cutCeiling
  gcongr
  · exact hwCeiling_mono hn hR
  · exact occCost_mono hD

theorem sepCeiling_mono {I I' : ℕ} (h : I ≤ I') : sepCeiling I ≤ sepCeiling I' := by
  unfold sepCeiling; gcongr

theorem bookCost_mono (p : Profile) {n n' R R' N N' D D' S S' : ℕ} (hn : n ≤ n') (hR : R ≤ R')
    (hN : N ≤ N') (hD : D ≤ D') (hS : S ≤ S') :
    bookCost p n R N D S ≤ bookCost p n' R' N' D' S' := by
  unfold bookCost
  gcongr
  · exact sepCeiling_mono (Nat.add_le_add hR hN)
  · exact cutCeiling_mono hn hR hD
  · exact disabledCost_mono hn hS

/-! ## Simplifications -/

theorem le_users {n : ℕ} (h0 : 0 < n) (c : ℝ≥0∞) : c ≤ n * c :=
  le_mul_of_one_le_left zero_le (by exact_mod_cast h0)

theorem hwCeiling_le {n R : ℕ} (hR : R ≤ n * 2 ^ 64) (hn : n ≤ 2 ^ 40) :
    hwCeiling n R ≤ n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 175)⁻¹) := by
  have hsq := cast_sq_le_users hR hn
  have ha := cast_le_abs hR hn
  unfold hwCeiling
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 68)⁻¹ + (n * 2 ^ (40 + 2 * 64)) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        n * 2 ^ 480 * 2 ^ (40 + 64) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        n * 2 ^ 640 * (2 ^ (40 + 64)) ^ 2 *
          (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹) := by
        gcongr
    _ = n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + (2 ^ 168 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
          2 ^ 480 * 2 ^ 104 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
          2 ^ 640 * 2 ^ 208 * (((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹))) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- **`E_cut ≤ n 2^-66`.** -/
theorem cutCeiling_le {n R D : ℕ} (hR : R ≤ n * 2 ^ 64) (hD : D ≤ n * 2 ^ 480) (hn : n ≤ 2 ^ 40) :
    cutCeiling n R D ≤ n * ((2 : ℝ≥0∞) ^ 66)⁻¹ := by
  have hDs := cast_sq_le_users hD hn
  unfold cutCeiling
  calc _ ≤ n * ((2 : ℝ≥0∞) ^ 92)⁻¹ + n * (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 175)⁻¹) +
        (n * 2 ^ (40 + 2 * 480)) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + n * ((2 : ℝ≥0∞) ^ 105)⁻¹ := by
        refine add_le_add (add_le_add (add_le_add le_rfl (hwCeiling_le hR hn)) (by gcongr))
          (occCost_le hD hn)
    _ = n * (((2 : ℝ≥0∞) ^ 92)⁻¹ + (((2 : ℝ≥0∞) ^ 68)⁻¹ + ((2 : ℝ≥0∞) ^ 175)⁻¹) +
        2 ^ 1000 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + ((2 : ℝ≥0∞) ^ 105)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

/-- `E_sep ≤ 2^-301` for `I ≤ 2^105`. -/
theorem sepCeiling_le {I : ℕ} (hI : I ≤ 2 ^ 105) : sepCeiling I ≤ ((2 : ℝ≥0∞) ^ 301)⁻¹ := by
  have h : (I : ℝ≥0∞) ≤ 2 ^ 105 := by exact_mod_cast hI
  unfold sepCeiling
  calc _ ≤ (2 ^ 105 : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        ((2 ^ 105 : ℝ≥0∞) + 1) ^ 2 * ((2 : ℝ≥0∞) ^ 512)⁻¹ +
        ((2 ^ 105 : ℝ≥0∞) * (2 ^ 105 + 1)) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by gcongr
    _ ≤ _ := by ennreal_num

/-- **`E_book ≤ n 2^-60`.** -/
theorem bookCost_le (p : Profile) {n R N D S : ℕ} (h0 : 0 < n) (hR : R ≤ n * 2 ^ 64)
    (hN : N ≤ n * 2 ^ 50) (hD : D ≤ n * 2 ^ 480) (hS : S ≤ n * 2 ^ 221) (hn : n ≤ 2 ^ 40) :
    bookCost p n R N D S ≤ n * ((2 : ℝ≥0∞) ^ 60)⁻¹ := by
  have hRa := cast_le_abs hR hn
  have hNa := cast_le_abs hN hn
  have hN' := cast_le_users hN
  have hDa := cast_le_abs hD hn
  have hL : (limit p : ℝ≥0∞) ≤ 2 ^ 20 := by exact_mod_cast limit_le p
  have hI : R + N ≤ 2 ^ 105 := by
    have h1 : R ≤ 2 ^ 104 := hR.trans (by rw [show 104 = 40 + 64 from rfl, pow_add]; gcongr)
    have h2 : N ≤ 2 ^ 90 := hN.trans (by rw [show 90 = 40 + 50 from rfl, pow_add]; gcongr)
    omega
  have h1 : ((2 : ℝ≥0∞) ^ 1856)⁻¹ ≤ n * ((2 : ℝ≥0∞) ^ 1088)⁻¹ :=
    le_trans (by gcongr <;> norm_num) (le_users h0 _)
  have h2 : ((R : ℝ≥0∞) ^ 2 + R * N) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ ≤
      n * (((2 ^ (40 + 64) : ℝ≥0∞) ^ 2 + 2 ^ (40 + 64) * 2 ^ (40 + 50)) *
        ((2 : ℝ≥0∞) ^ 1088)⁻¹) :=
    le_trans (by gcongr) (le_users h0 _)
  have h3 : sepCeiling (R + N) ≤ n * ((2 : ℝ≥0∞) ^ 301)⁻¹ :=
    (sepCeiling_le hI).trans (le_users h0 _)
  unfold bookCost
  calc _ ≤ n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹) + n * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        n * (((2 ^ (40 + 64) : ℝ≥0∞) ^ 2 + 2 ^ (40 + 64) * 2 ^ (40 + 50)) *
          ((2 : ℝ≥0∞) ^ 1088)⁻¹) + n * ((2 : ℝ≥0∞) ^ 301)⁻¹ +
        (n * 2 ^ 50) * 2 ^ (40 + 480) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
        1024 * (n * 2 ^ 50) * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        n * ((2 : ℝ≥0∞) ^ 66)⁻¹ + n * ((2 : ℝ≥0∞) ^ 67)⁻¹ := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl h1) h2) h3) (by gcongr)) (by gcongr)) (cutCeiling_le hR hD hn))
          (disabledCost_le hS hn)
    _ = n * (((2 : ℝ≥0∞) ^ 62)⁻¹ + ((2 : ℝ≥0∞) ^ 140)⁻¹ + ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        ((2 ^ 104 : ℝ≥0∞) ^ 2 + 2 ^ 104 * 2 ^ 90) * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        ((2 : ℝ≥0∞) ^ 301)⁻¹ +
        2 ^ 50 * 2 ^ 520 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ + 1024 * 2 ^ 50 * 2 ^ 20 * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        ((2 : ℝ≥0∞) ^ 66)⁻¹ + ((2 : ℝ≥0∞) ^ 67)⁻¹) := by ring
    _ ≤ _ := by gcongr; ennreal_num

end
end leanSphincs.QuantumGame.Multi.Qrpm
