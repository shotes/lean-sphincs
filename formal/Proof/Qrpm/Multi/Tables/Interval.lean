module

public import Proof.Qrpm.Multi.Tables.Coefficients

@[expose] public section

/-!
# Two-sided integer enclosure of a row of `rawAt`

In units of `2^-288`, `loAmp`/`hiAmp` enclose `ampAt` at the row population and price for every
slot count `m` and depth `q`, so `rowRaw = ampAt²` lies between two squares of integers over
`2^576` in the useful range. `curve_row` identifies the certified curve at the endpoint population
and cap with the clipped row, and `curve_le_row` compares every smaller population with it.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Tables

open Spec Stopped Curves Parallel.Certificate
open Multi.Tables (rowPrice rowCap root_users users_pos certPrice_le_row rowPrice_shared
  rowPrice_perUser)
open scoped ENNReal

theorem dyad_shift (n e f : ℕ) : dyad (n * 2^f) (e + f) = dyad n e := by
  unfold dyad
  rw [Nat.cast_mul, pow_add, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.mul_div_mul_right _ _ (by positivity) (by finiteness)]

theorem dyad_mul_inv (n e f : ℕ) : dyad n e * ((2 : ℝ≥0∞)^f)⁻¹ = dyad n (e + f) := by
  unfold dyad
  rw [div_eq_mul_inv, div_eq_mul_inv, two_pow_inv_eq, mul_assoc]

theorem dyad_div (n e f : ℕ) : dyad n e / 2^f = dyad n (e + f) := by
  rw [div_eq_mul_inv, dyad_mul_inv]

theorem users_le (k : Fin 4) : users k ≤ 2^40 :=
  Nat.pow_le_pow_right (by norm_num) (by have := k.isLt; omega)

/-- `2^288 · 2^-27 √(users k)`. -/
def floorNum (k : Fin 4) : ℕ := 2^(5 * (k.val + 1)) * 2^261

theorem floor_amp (k : Fin 4) :
    (users k : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2^27)⁻¹ = dyad (floorNum k) 288 := by
  rw [root_users, floorNum, show 288 = 27 + 261 from rfl, dyad_shift, dyad, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_mul_inv]

/-- Integer lower amplitude in units of `2^-288`. -/
def loAmp (p : Profile) (l : Policy) (k : Fin 4) (m q : ℕ) : ℕ :=
  q * Nat.sqrt (m * aLo p l k ^ 2) + 161 * Nat.sqrt (m * q * limit p * 2^416) + floorNum k

/-- Integer upper amplitude in units of `2^-288`. -/
def hiAmp (p : Profile) (l : Policy) (k : Fin 4) (m q : ℕ) : ℕ :=
  q * (Nat.sqrt (m * aHi p l k ^ 2) + 1) + 161 * (Nat.sqrt (m * q * limit p * 2^416) + 1) +
    floorNum k

theorem amp_bracket (p : Profile) (l : Policy) (k : Fin 4) (m q : ℕ) :
    dyad (loAmp p l k m q) 288 ≤ ampAt p (users k) m q (rowPrice p l k) ∧
      ampAt p (users k) m q (rowPrice p l k) ≤ dyad (hiAmp p l k m q) 288 := by
  obtain ⟨cl, cu⟩ := coeff_bracket p l k
  set c := coeffAt (rowPrice p l k)
  have e288 : (288 : ℕ) = 208 + 80 := rfl
  have hq (s : ℕ) : dyad (q * s) 288 = q * dyad s 208 / 2^80 := by
    rw [mul_div_assoc, dyad_div, ← e288, dyad_mul]
  have dl : dyad (q * Nat.sqrt (m * aLo p l k ^ 2)) 288 ≤ c * q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^80 :=
    calc _ = q * dyad (Nat.sqrt (m * aLo p l k ^ 2)) 208 / 2^80 := hq _
      _ ≤ q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * dyad (aLo p l k) 208) / 2^80 := by
        rw [products]; gcongr; exact (radical _ 208).1
      _ ≤ q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * c) / 2^80 := by gcongr
      _ = _ := by simp only [div_eq_mul_inv]; ring
  have du : c * q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^80 ≤
      dyad (q * (Nat.sqrt (m * aHi p l k ^ 2) + 1)) 288 :=
    calc _ = q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * c) / 2^80 := by simp only [div_eq_mul_inv]; ring
      _ ≤ q * ((m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * dyad (aHi p l k) 208) / 2^80 := by gcongr
      _ ≤ q * dyad (Nat.sqrt (m * aHi p l k ^ 2) + 1) 208 / 2^80 := by
        rw [products]; gcongr; exact (radical _ 208).2
      _ = _ := (hq _).symm
  have hw : ((m * q * limit p : ℕ) : ℝ≥0∞) * (2^160)⁻¹ =
      dyad (m * q * limit p * 2^416) (2 * 288) := by
    rw [show 2 * 288 = 160 + 416 from rfl, dyad_shift, dyad, div_eq_mul_inv]
  have hf := floor_amp k
  obtain ⟨wl, wu⟩ := radical (m * q * limit p * 2^416) 288
  unfold ampAt loAmp hiAmp
  rw [hw, hf]
  constructor
  · rw [← dyad_add, ← dyad_add, ← dyad_mul 161, Nat.cast_ofNat]
    gcongr
  · rw [← dyad_add, ← dyad_add, ← dyad_mul 161, Nat.cast_ofNat]
    gcongr

/-- The row value of `rawAt`: endpoint population, cap and price. -/
noncomputable def rowRaw (p : Profile) (l : Policy) (k : Fin 4) (m q : ℕ) : ℝ≥0∞ :=
  rawAt p (users k) (rowCap p l k) m q (rowPrice p l k)

theorem enclose (p : Profile) (l : Policy) (k : Fin 4) {m q : ℕ} (hw : m * q ≤ 2^151) :
    dyad (loAmp p l k m q ^ 2) 576 ≤ rowRaw p l k m q ∧
      rowRaw p l k m q ≤ dyad (hiAmp p l k m q ^ 2) 576 := by
  obtain ⟨al, au⟩ := amp_bracket p l k m q
  rw [rowRaw, rawAt_of_range p _ _ (users_pos k) (users_le k) hw, show 576 = 2 * 288 from rfl,
    ← dyad_sq, ← dyad_sq]
  exact ⟨pow_le_pow_left' al 2, pow_le_pow_left' au 2⟩

theorem rowRaw_le {p : Profile} {l : Policy} {k : Fin 4} {m q n e : ℕ} (hw : m * q ≤ 2^151)
    (h : hiAmp p l k m q ^ 2 * 2^e ≤ n * 2^576) : rowRaw p l k m q ≤ dyad n e :=
  (enclose p l k hw).2.trans (dyad_le.mpr h)

theorem lt_rowRaw {p : Profile} {l : Policy} {k : Fin 4} {m q n e : ℕ} (hw : m * q ≤ 2^151)
    (h : n * 2^576 < loAmp p l k m q ^ 2 * 2^e) : dyad n e < rowRaw p l k m q :=
  lt_of_lt_of_le (dyad_lt.mpr h) (enclose p l k hw).1

/-! ### Rows of the certified curve -/

/-- At the endpoint population and cap, the certified price is the row price. -/
theorem certPrice_row (p : Profile) (l : Policy) (k : Fin 4) :
    certPrice p (users k) (cap p (users k) l) = rowPrice p l k := by
  cases l
  · rw [cap, certPrice_shared p (users_pos k), rowPrice_shared]
  · rw [cap, rowPrice_perUser]
    exact certPrice_perUser p k

theorem curve_row (p : Profile) (l : Policy) (k : Fin 4) (m q : ℕ) :
    curve p (users k) (cap p (users k) l) m q = min 1 (rowRaw p l k m q) := by
  rw [curve, raw, certPrice_row, rowRaw, rowCap]

/-- Every positive population up to the row, at its own cap under the same policy. -/
theorem curve_le_row (p : Profile) (l : Policy) (k : Fin 4) {n : ℕ} (m q : ℕ) (hn : 0 < n)
    (hu : n ≤ users k) : curve p n (cap p n l) m q ≤ min 1 (rowRaw p l k m q) :=
  curveAt_mono p hu le_rfl le_rfl (certPrice_le_row p l k hn hu)

theorem row_mono (p : Profile) (l : Policy) (k : Fin 4) {m q m' q' : ℕ} (hw : m * q ≤ m' * q')
    (hq : q ≤ q') : min 1 (rowRaw p l k m q) ≤ min 1 (rowRaw p l k m' q') :=
  curveAt_mono p le_rfl hw hq le_rfl

end leanSphincs.QuantumGame.Multi.Qrpm.Tables
