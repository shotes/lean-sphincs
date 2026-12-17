module

public import Proof.Qrpm.Multi.Curve
public import Proof.Quantum.Multi.Tiers

@[expose] public section

/-!
# The depth coefficient of the sixteen evaluated rows

A row is a profile, a signing policy and a population `users k`, at the endpoint cap and the row
price `Multi.Tables.rowPrice p l k` (the single-key certificate for the shared cap, the `2^ν` tier
for the `n * s` total cap). `radix` is `⌊2^208 √(6 (1 + 2^160 d + 2^-8))⌋` at that price, checked by a
cleared-denominator comparison; `aLo`, `aHi = aLo + 6` bracket `2^208 · coeffAt d`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec Stopped Curves Parallel.Certificate
open Multi.Tables (frac fits Bracket root_bracket frac_add natCast_mul_frac inv_pow_eq_frac
  rowPrice priceNum priceDen priceDen_ne_zero)
open scoped ENNReal

/-- `⌊2^208 √(6 (1 + 2^160 d + 2^-8))⌋` at the row price. -/
def radix : Profile → Policy → Fin 4 → ℕ
  | .standard, .shared => ![1204189908081938779831792794305452772311802290667559917560953002, 1204189908081938779831792794305452772311802290667559917560953002, 1204189908081938779831792794305452772311802290667559917560953002, 1204189908081938779831792794305452772311802290667559917560953002]
  | .standard, .perUser => ![6951836085510860697018258793580999502541416522232186360124453439, 50871604780256292081200771209282041893808989842943423641317117911, 218737759863386769073527872258563035274822584143578206378123701940, 774915950940625220520121187800980783150707783665633192953844210987]
  | .automated, .shared => ![1615626433131689576657683221345078865645294724157815073624179424, 1615626433131689576657683221345078865645294724157815073624179424, 1615626433131689576657683221345078865645294724157815073624179424, 1615626433131689576657683221345078865645294724157815073624179424]
  | .automated, .perUser => ![4807708386424847081778562597700468198649882276151679807009113100, 19238788977836106031146816096545058288125718541125897537220334646, 70357904689590700514271423835599255298503544421426065718112645101, 231737105324192346449123096354595382986742936169586262423723258267]

/-- Numerator of `6 (1 + 2^160 d + 2^-8)` over `radDen`. -/
def radNum (p : Profile) (l : Policy) (k : Fin 4) : ℕ :=
  6 * ((priceDen p l k + 2^160 * priceNum p l k) * 2^8 + priceDen p l k)

def radDen (p : Profile) (l : Policy) (k : Fin 4) : ℕ := priceDen p l k * 2^8

theorem radixTest (p : Profile) (l : Policy) :
    ∀ k : Fin 4, fits (radNum p l k) (radDen p l k) (radix p l k) = true := by
  cases p <;> cases l <;> decide +kernel

theorem radDen_ne_zero (p : Profile) (l : Policy) (k : Fin 4) : radDen p l k ≠ 0 :=
  Nat.mul_ne_zero (priceDen_ne_zero p l k) (by positivity)

theorem rad_eq (p : Profile) (l : Policy) (k : Fin 4) :
    6 * (1 + 2^160 * rowPrice p l k + (2^8)⁻¹) = frac (radNum p l k) (radDen p l k) := by
  have hd := priceDen_ne_zero p l k
  have h1 : (1 : ℝ≥0∞) = frac 1 1 := by simp [frac]
  have h2 : (2 : ℝ≥0∞) ^ 160 = ((2^160 : ℕ) : ℝ≥0∞) := by norm_cast
  rw [rowPrice, h1, h2, natCast_mul_frac, frac_add one_ne_zero hd, inv_pow_eq_frac,
    frac_add (Nat.mul_ne_zero one_ne_zero hd) (by positivity),
    show (6 : ℝ≥0∞) = ((6 : ℕ) : ℝ≥0∞) from Nat.cast_ofNat.symm, natCast_mul_frac]
  unfold radNum radDen
  simp only [one_mul, mul_one]

/-- Lower endpoint of `2^208 · coeffAt d` at the row price. -/
def aLo (p : Profile) (l : Policy) (k : Fin 4) : ℕ := 17 * 2^208 + 2^183 + 6 * radix p l k

def aHi (p : Profile) (l : Policy) (k : Fin 4) : ℕ := aLo p l k + 6

theorem coeff_bracket (p : Profile) (l : Policy) (k : Fin 4) :
    dyad (aLo p l k) 208 ≤ coeffAt (rowPrice p l k) ∧
      coeffAt (rowPrice p l k) ≤ dyad (aHi p l k) 208 := by
  have h17 : (17 : ℝ≥0∞) = dyad (17 * 2^208) 208 := by
    apply le_antisymm <;> unfold dyad <;> ennreal_num
  have h25 : ((2 : ℝ≥0∞)^25)⁻¹ = dyad (2^183) 208 := by
    apply le_antisymm <;> unfold dyad <;> ennreal_num
  have h (r : ℕ) : 17 + ((2 : ℝ≥0∞)^25)⁻¹ + 6 * dyad r 208 =
      dyad (17 * 2^208 + 2^183 + 6 * r) 208 := by
    rw [h17, h25, ← Nat.cast_ofNat (n := 6), dyad_mul, dyad_add, dyad_add]
  obtain ⟨hl, hu⟩ := root_bracket (radDen_ne_zero p l k) (radixTest p l k)
  rw [coeffAt, rad_eq]
  constructor
  · rw [aLo, ← h]
    gcongr
  · rw [aHi, aLo, show 17 * 2^208 + 2^183 + 6 * radix p l k + 6 =
      17 * 2^208 + 2^183 + 6 * (radix p l k + 1) by ring, ← h]
    gcongr

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
