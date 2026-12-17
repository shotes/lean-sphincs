module

public import Proof.Qrpm.Multi.FloorSwitch

@[expose] public section

/-!
# The closed square-root ledger of the joint game, before rounding

Scalar arithmetic only. `u = 2^-160`, `W = m q`, `x = q √m`, `L = limit p`,
`t = attempts p n B`, `Kp = reads p n B`, `G = 1024`; all counts at their majorants
`R = roundBound n`, `Nₜ = trialBound n`, `D = labelBound n`, `S = singleBound n`,
`M = edgeBound n`, `Y = requestBound n`. The rows of `ledger p n B m q d` are the §7 sum, in
order:

| stage | amplitude |
|---|---|
| two switches and public fields | `H(δS, βS) + H(δR, βR) + √(C u)` (`switchRow`) |
| static truncation and change of variables | `√E_static` (`staticRow`) |
| projection | `√E_proj` (`projectionRow`) |
| grouped hidden graph | `12 √2 x / 2^80 + √(2 Kp u)` (`groupedRow`, `grouped_le`) |
| physical cut, both comparisons | `2 Sscan + √E_cut`, `Sscan = √((6 G W + G Kp + 38 t) L u)` (`cutRow`) |
| contact | `√(2 (6 W + Kp) u)` (`contactRow`) |
| joint sectors | `√E_book` (`sectorRow`) |
| surviving bank and judge | `(6 x + 4096) √(6 (u + d + 2^-168)) + 2^-42 + t fSign` (`bankRow`) |

`ledger_le_ampAt`: at `0 < n ≤ 2^40` and `d ≤ certPrice p n B` the sum is at most
`ampAt p n m q d + extraFee p n B`. The amplitude `ampAt` charges `a(d) x / 2^80` for depth,
`161 √(W L u)` for work, and `2^-27 √n` for the fixed terms. The depth coefficient is exactly
`17 + 2^-25 + 6 · 2^80 √(6 (u + d + 2^-168))` (`depth_split`; `12 √2 ≤ 17`) and the work
coefficient uses `2 √(6 G) + √12 ≤ 161` with `L ≥ 1`. When `B ≤ n p.limit` the fixed terms
cover all signing fees; otherwise `extraFee` charges `B fSign`. `le_rawAt` gives the squared
bound across both guards of `amendedRaw`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 600
set_option maxRecDepth 20000

/-- `√(W L u)`: the work amplitude of `ampAt` without its coefficient `161`. -/
def workAmp (p : Profile) (m q : ℕ) : ℝ≥0∞ :=
  (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- `√(2 Kp u)`: the classical reads at hidden mass `κ = 2 u`. -/
def readsAmp (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  ((reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)

/-- `Sscan = √((6 G W + G Kp + 38 t) L u)`, one physical scan comparison, `G = 1024`. -/
def scanAmp (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ) : ℝ≥0∞) *
    ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ)

/-- Static truncation and change of variables: `√E_static`. -/
def staticRow (p : Profile) (n : ℕ) : ℝ≥0∞ := staticCost p n (roundBound n) ^ (2⁻¹ : ℝ)

/-- Projection: `√E_proj`. -/
def projectionRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  projectionCost p n (singleBound n) ^ (2⁻¹ : ℝ)

/-- Grouped hidden graph: `12 √2 q √m / 2^80 + √(2 Kp u)`. -/
def groupedRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2 ^ 80 + readsAmp p n B

/-- Physical cut, both comparisons: `2 Sscan + √E_cut`. -/
def cutRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  2 * scanAmp p n B m q + cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ)

/-- Contact: `√(2 (6 W + Kp) u)`. -/
def contactRow (p : Profile) (n B m q : ℕ) : ℝ≥0∞ :=
  ((6 * ((m * q : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ)

/-- Joint sectors: `√E_book`. -/
def sectorRow (p : Profile) (n : ℕ) : ℝ≥0∞ :=
  bookCost p n (roundBound n) (trialBound n) (labelBound n) (singleBound n) ^ (2⁻¹ : ℝ)

/-- Surviving bank and judge: `(6 q √m + 4096) √(6 (u + d + 2^-168)) + 2^-42 + t fSign`. -/
def bankRow (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  (6 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) + 4096) * Parallel.Qrpm.portRateAt d +
    ((2 : ℝ≥0∞) ^ 42)⁻¹ + attempts p n B * fSign p

/-- **The §7 square-root ledger.** -/
def ledger (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  switchRow p n B m q (edgeBound n) (requestBound n) + staticRow p n + projectionRow p n +
    groupedRow p n B m q + cutRow p n B m q + contactRow p n B m q + sectorRow p n +
    bankRow p n B m q d

/-- The signing fee outside the range covered by the fixed amplitude. -/
def extraFee (p : Profile) (n B : ℕ) : ℝ≥0∞ :=
  if B ≤ n * p.limit then 0 else (B : ℝ≥0∞) * fSign p

/-- The guarded squared amplitude with the extra signing fee. -/
def amendedRaw (p : Profile) (n B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  if n = 0 then 0 else if 2^40 < n ∨ 2^151 < m * q then 1 else
    (ampAt p n m q d + extraFee p n B) ^ 2

/-! ## Row estimates -/

section rows

variable (p : Profile) {n : ℕ} (B m q : ℕ)

theorem staticRow_le (hn : n ≤ 2 ^ 40) :
    staticRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 39)⁻¹ :=
  (ENNReal.rpow_le_rpow (staticCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem projectionRow_le (hn : n ≤ 2 ^ 40) :
    projectionRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 33)⁻¹ :=
  (ENNReal.rpow_le_rpow (projectionCost_le p le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem sectorRow_le (h0 : 0 < n) (hn : n ≤ 2 ^ 40) :
    sectorRow p n ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 30)⁻¹ :=
  (ENNReal.rpow_le_rpow (bookCost_le p h0 le_rfl le_rfl le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

theorem cutCeiling_root_le (hn : n ≤ 2 ^ 40) :
    cutCeiling n (roundBound n) (labelBound n) ^ (2⁻¹ : ℝ) ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 33)⁻¹ :=
  (ENNReal.rpow_le_rpow (cutCeiling_le le_rfl le_rfl hn) (by norm_num)).trans
    (root_users_le (by ennreal_num))

/-- `√(2 Kp u) ≤ 2^-54 √n`. -/
theorem readsAmp_le (h0 : 0 < n) :
    readsAmp p n B ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 54)⁻¹ := by
  have h := cast_le_users (reads_le p B h0)
  unfold readsAmp
  calc _ ≤ ((n : ℝ≥0∞) * (2 ^ 50 * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹))) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc (n : ℝ≥0∞)]
        exact rpow_inv_two_mono (mul_le_mul' h le_rfl)
    _ ≤ _ := root_users_le (by ennreal_num)

/-- **The grouped hidden comparison**: `√(4 · 6 q · μ) + √ν` with quantum weight `μ ≤ 6 W κ`,
`κ = 2 u`, and classical read weight `ν ≤ Kp κ` is the grouped row
`12 √2 q √m / 2^80 + √(2 Kp u)`. -/
theorem grouped_le {μ ν : ℝ≥0∞}
    (hμ : μ ≤ 6 * ((m * q : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹))
    (hν : ν ≤ (reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) :
    (4 * (6 * (q : ℝ≥0∞)) * μ) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) ≤ groupedRow p n B m q := by
  unfold groupedRow readsAmp
  refine add_le_add (root_le_of_le_sq ?_) (ENNReal.rpow_le_rpow hν (by norm_num))
  have hm : ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = m := Grades.sq_rpow_inv_two _
  have h2 : ((2 : ℝ≥0∞) ^ (2⁻¹ : ℝ)) ^ 2 = 2 := Grades.sq_rpow_inv_two _
  have hu : ((2 : ℝ≥0∞) ^ 160)⁻¹ = (((2 : ℝ≥0∞) ^ 80)⁻¹) ^ 2 := by
    rw [← ENNReal.inv_pow, ← pow_mul]
  calc 4 * (6 * (q : ℝ≥0∞)) * μ ≤
        4 * (6 * (q : ℝ≥0∞)) * (6 * ((m * q : ℕ) : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) := by
        gcongr
    _ = _ := by
        simp only [div_eq_mul_inv, mul_pow, hm, h2, hu]
        push_cast
        ring

/-- `Sscan ≤ (315 / 4) √(W L u) + 2^-39 √n`, using `(G Kp + 38 t) L ≤ n 2^81`. -/
theorem scanAmp_le (h0 : 0 < n) :
    scanAmp p n B m q ≤ 315 / 4 * workAmp p m q +
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 39)⁻¹ := by
  have hK := reads_mul_limit_le p B h0
  have ht := attempts_mul_limit_le p n B
  have hc : ((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ) ≤
      6144 * (m * q * limit p) + n * 2 ^ 81 := by
    have e : (6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p =
        6144 * (m * q * limit p) + (1024 * (reads p n B * limit p) +
          38 * (attempts p n B * limit p)) := by ring
    rw [e]
    omega
  have hc' : ((((6144 * (m * q) + 1024 * reads p n B + 38 * attempts p n B) * limit p : ℕ)) :
      ℝ≥0∞) ≤ 6144 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ 81 := by
    exact_mod_cast hc
  unfold scanAmp
  calc _ ≤ ((6144 * ((m * q * limit p : ℕ) : ℝ≥0∞) + n * 2 ^ 81) *
          ((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) := by gcongr
    _ ≤ (6144 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) +
          ((n : ℝ≥0∞) * (2 ^ 81 * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [add_mul, mul_assoc, mul_assoc (n : ℝ≥0∞)]
        exact root_add_le _ _
    _ ≤ _ := by
        rw [root_mul]
        exact add_le_add (mul_le_mul' (root_le_of_le_sq (by ennreal_num)) le_rfl)
          (root_users_le (by ennreal_num))

/-- `√((6 W + Kp) 2 u) ≤ (7 / 2) √(W L u) + 2^-54 √n`, as `L ≥ 1`. -/
theorem contactRow_le (h0 : 0 < n) :
    contactRow p n B m q ≤
      7 / 2 * workAmp p m q + (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * ((2 : ℝ≥0∞) ^ 54)⁻¹ := by
  have hW : ((m * q : ℕ) : ℝ≥0∞) ≤ ((m * q * limit p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (one_le_limit p)
  have e : (6 * ((m * q : ℕ) : ℝ≥0∞) + reads p n B) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) =
      12 * ((m * q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹ +
        (reads p n B : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞) ^ 160)⁻¹) := by ring
  unfold contactRow
  rw [e]
  refine (root_add_le _ _).trans (add_le_add ?_ (readsAmp_le p B h0))
  calc _ ≤ (12 * (((m * q * limit p : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 160)⁻¹)) ^ (2⁻¹ : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ = (12 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * workAmp p m q := root_mul _ _
    _ ≤ _ := by gcongr; exact root_le_of_le_sq (by ennreal_num)

/-- The `6 · 2^-31 √n` fixed allowance covers the signing fee up to `B = n p.limit`. -/
theorem fee_le (hn : n ≤ 2 ^ 40) :
    (attempts p n B : ℝ≥0∞) * fSign p ≤
      (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) + extraFee p n B := by
  unfold extraFee
  split
  · rename_i hB
    rw [add_zero]
    calc _ ≤ (n : ℝ≥0∞) * (6 * ((2 : ℝ≥0∞) ^ 51)⁻¹) := attempts_mul_fSign_le_six p n B hB
      _ ≤ ((n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * 2 ^ 20) * (6 * ((2 : ℝ≥0∞) ^ 51)⁻¹) := by
          gcongr; exact natCast_le_root hn
      _ = (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (6 * (2 ^ 20 * ((2 : ℝ≥0∞) ^ (20 + 31))⁻¹)) := by ring
      _ = _ := by rw [pow_mul_inv_pow]
  · refine le_add_left ?_
    have ht : attempts p n B ≤ B := min_le_left _ _
    gcongr

end rows

/-! ## The ledger against the curve's amplitude -/

/-- **§7: the ledger is at most `ampAt + extraFee`** at `0 < n ≤ 2^40` and any certified price,
for all widths and depths. -/
theorem ledger_le_ampAt (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} (h0 : 0 < n) (hn : n ≤ 2 ^ 40)
    (hd : d ≤ certPrice p n B) : ledger p n B m q d ≤ ampAt p n m q d + extraFee p n B := by
  have hr : 1 ≤ (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) := one_le_root h0
  have he := entry_le_certPrice p hn hd
  set x := (q : ℝ≥0∞) * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hx
  set w := workAmp p m q with hw
  set r := (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) with hrr
  set ρ := Parallel.Qrpm.portRateAt d with hρ
  have hS := switchRow_le p (B := B) (m := m) (q := q) h0 hn (M := edgeBound n)
    (Y := requestBound n) le_rfl le_rfl
  have hscan := scanAmp_le p B m q h0
  have hg : 12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) * x / 2 ^ 80 ≤ 17 * x / 2 ^ 80 := by
    gcongr
    calc 12 * (2 : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 12 * (17 / 12) := by
          gcongr; exact root_le_of_le_sq (by ennreal_num)
      _ = 17 := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hbank : bankRow p n B m q d ≤ 6 * x * ρ +
      r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) +
      (r * (6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) + extraFee p n B) := by
    have hconst : ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹ ≤
        r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) :=
      le_mul_of_one_le_left zero_le hr
    unfold bankRow
    rw [add_mul]
    calc 6 * x * ρ + 4096 * ρ + ((2 : ℝ≥0∞) ^ 42)⁻¹ + attempts p n B * fSign p ≤
        6 * x * ρ + ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹ +
          (r * (6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) + extraFee p n B) := by
          exact add_le_add (add_le_add (add_le_add le_rfl he) le_rfl) (fee_le p B hn)
      _ = 6 * x * ρ + (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) +
          (r * (6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) + extraFee p n B) := by ring
      _ ≤ _ := by gcongr
  unfold ledger cutRow groupedRow
  calc _ ≤ (((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 9 * (r * ((2 : ℝ≥0∞) ^ 56)⁻¹)) +
        r * ((2 : ℝ≥0∞) ^ 39)⁻¹ + r * ((2 : ℝ≥0∞) ^ 33)⁻¹ +
        (17 * x / 2 ^ 80 + r * ((2 : ℝ≥0∞) ^ 54)⁻¹) +
        (2 * (315 / 4 * w + r * ((2 : ℝ≥0∞) ^ 39)⁻¹) + r * ((2 : ℝ≥0∞) ^ 33)⁻¹) +
        (7 / 2 * w + r * ((2 : ℝ≥0∞) ^ 54)⁻¹) + r * ((2 : ℝ≥0∞) ^ 30)⁻¹ +
        (6 * x * ρ + r * (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) +
          (r * (6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) + extraFee p n B)) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          (add_le_add hS (staticRow_le p hn)) (projectionRow_le p hn))
          (add_le_add hg (readsAmp_le p B h0)))
          (add_le_add (mul_le_mul' le_rfl hscan) (cutCeiling_root_le hn)))
          (contactRow_le p B m q h0)) (sectorRow_le p h0 hn)) hbank
    _ = (17 * x / 2 ^ 80 + ((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 6 * x * ρ) +
        (2 * (315 / 4) + 7 / 2) * w +
        r * (9 * ((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ + ((2 : ℝ≥0∞) ^ 33)⁻¹ +
          ((2 : ℝ≥0∞) ^ 54)⁻¹ + 2 * ((2 : ℝ≥0∞) ^ 39)⁻¹ + ((2 : ℝ≥0∞) ^ 33)⁻¹ +
          ((2 : ℝ≥0∞) ^ 54)⁻¹ + ((2 : ℝ≥0∞) ^ 30)⁻¹ +
          (((2 : ℝ≥0∞) ^ 56)⁻¹ + ((2 : ℝ≥0∞) ^ 42)⁻¹) + 6 * ((2 : ℝ≥0∞) ^ 31)⁻¹) +
        extraFee p n B := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ (17 * x / 2 ^ 80 + ((2 : ℝ≥0∞) ^ 25)⁻¹ * x / 2 ^ 80 + 6 * x * ρ) + 161 * w +
        r * ((2 : ℝ≥0∞) ^ 27)⁻¹ + extraFee p n B := by
        gcongr
        · ennreal_num
        · ennreal_num
    _ = ampAt p n m q d + extraFee p n B := by
        rw [ampAt, depth_split]
        rfl

/-- A probability at most one, zero without keys, whose square root is at most the ledger in
the useful range is at most `amendedRaw`. -/
theorem le_rawAt (p : Profile) {n B m q : ℕ} {d : ℝ≥0∞} {win : ℝ≥0∞}
    (hd : d ≤ certPrice p n B) (h1 : win ≤ 1) (hzero : n = 0 → win = 0)
    (h : 0 < n → n ≤ 2 ^ 40 → m * q ≤ 2 ^ 151 → win ^ (2⁻¹ : ℝ) ≤ ledger p n B m q d) :
    win ≤ amendedRaw p n B m q d := by
  unfold amendedRaw
  split
  · exact (hzero ‹n = 0›).le
  · rename_i h0
    split
    · exact h1
    · rename_i hr
      obtain ⟨hn, hw⟩ := not_or.mp hr
      exact le_sq_of_root_le ((h (Nat.pos_of_ne_zero h0) (not_lt.mp hn) (not_lt.mp hw)).trans
        (ledger_le_ampAt p (Nat.pos_of_ne_zero h0) (not_lt.mp hn) hd))

end
end leanSphincs.QuantumGame.Multi.Qrpm
