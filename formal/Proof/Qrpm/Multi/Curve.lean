module

public import Proof.Qrpm.Parallel.Arithmetic
public import Proof.Qrpm.Parallel.Curve
public import Proof.Quantum.Multi.Population

@[expose] public section

/-!
# Multi-user QRPM curve

Scalar arithmetic only. For `n` keys, `B` signing attempts in total, `m` query slots per layer,
depth `q` and a price `d`, the squared amplitude is

`(a(d) q √m / 2^80 + 161 √(m q L / 2^160) + 2^-27 √n)²`, `a(d) = 17 + 2^-25 + 6 √(6 (1 + 2^160 d + 2^-8))`

in the useful range `0 < n ≤ 2^40`, `m q ≤ 2^151`; `rawAt` is `0` without keys and `1` outside the
range. `raw` and `curve` evaluate it at the certified price `Multi.certPrice`. Only the clipped
`curve` is monotone across the guards (`curveAt_mono`).
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec Stopped Curves
open scoped ENNReal

abbrev Mode := Parallel.Qrpm.Mode

noncomputable section

/-- `a(d) = 17 + 2^-25 + 6 √(6 (1 + 2^160 d + 2^-8))`, the coefficient of `q √m / 2^80`. -/
def coeffAt (d : ℝ≥0∞) : ℝ≥0∞ :=
  17 + (2^25)⁻¹ + 6 * (6 * (1 + 2^160 * d + (2^8)⁻¹)) ^ (2⁻¹ : ℝ)

/-- The amplitude `a(d) q √m / 2^80 + 161 √(m q L u) + 2^-27 √n`. -/
def ampAt (p : Profile) (n m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  coeffAt d * q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^80 +
    161 * (((m * q * limit p : ℕ) : ℝ≥0∞) * (2^160)⁻¹) ^ (2⁻¹ : ℝ) +
    (n : ℝ≥0∞) ^ (2⁻¹ : ℝ) * (2^27)⁻¹

/-- The guarded squared amplitude: `0` without keys, `1` beyond `2^40` keys or `2^151` work. -/
def rawAt (p : Profile) (n _B m q : ℕ) (d : ℝ≥0∞) : ℝ≥0∞ :=
  if n = 0 then 0 else if 2^40 < n ∨ 2^151 < m * q then 1 else ampAt p n m q d ^ 2

/-- The curve before the trivial cap, at the certified price. -/
def raw (p : Profile) (n B m q : ℕ) : ℝ≥0∞ := rawAt p n B m q (certPrice p n B)

def curve (p : Profile) (n B m q : ℕ) : ℝ≥0∞ := min 1 (raw p n B m q)

/-! ### Shape -/

theorem rawAt_zero (p : Profile) (B m q : ℕ) (d : ℝ≥0∞) : rawAt p 0 B m q d = 0 := by
  simp [rawAt]

theorem rawAt_users (p : Profile) {n : ℕ} (B m q : ℕ) (d : ℝ≥0∞) (hn : 2^40 < n) :
    rawAt p n B m q d = 1 := by
  have : n ≠ 0 := by omega
  rw [rawAt, ite_eq_right this, ite_eq_left (Or.inl hn)]

theorem rawAt_work (p : Profile) {n m q : ℕ} (B : ℕ) (d : ℝ≥0∞) (h0 : 0 < n)
    (hw : 2^151 < m * q) : rawAt p n B m q d = 1 := by
  rw [rawAt, ite_eq_right h0.ne', ite_eq_left (Or.inr hw)]

theorem rawAt_of_range (p : Profile) {n m q : ℕ} (B : ℕ) (d : ℝ≥0∞) (h0 : 0 < n)
    (hn : n ≤ 2^40) (hw : m * q ≤ 2^151) : rawAt p n B m q d = ampAt p n m q d ^ 2 := by
  rw [rawAt, ite_eq_right h0.ne', ite_eq_right (not_or.2 ⟨not_lt.2 hn, not_lt.2 hw⟩)]

theorem rawAt_le_sq (p : Profile) {n m q : ℕ} (B : ℕ) (d : ℝ≥0∞) (hn : n ≤ 2^40)
    (hw : m * q ≤ 2^151) : rawAt p n B m q d ≤ ampAt p n m q d ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [rawAt_zero]; exact zero_le
  · exact (rawAt_of_range p B d h hn hw).le

theorem two_pow_inv_eq (a b : ℕ) :
    ((2 : ℝ≥0∞) ^ (a + b))⁻¹ = (2 ^ a)⁻¹ * (2 ^ b)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]

/-- `a(d) = 17 + 2^-25 + 6 · 2^80 √(6 (u + d + 2^-168))`, the per-port rate of the scalar ledger. -/
theorem coeffAt_eq (d : ℝ≥0∞) :
    coeffAt d = 17 + (2^25)⁻¹ + 6 * 2^80 * Parallel.Qrpm.portRateAt d := by
  have h160 : (2 : ℝ≥0∞) ^ 160 * (2^160)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  have h168 : (2 : ℝ≥0∞) ^ 160 * (2^168)⁻¹ = (2^8)⁻¹ := by
    rw [show 168 = 160 + 8 from rfl, two_pow_inv_eq, ← mul_assoc, h160, one_mul]
  have e : 6 * (1 + 2^160 * d + (2^8)⁻¹) =
      ((2 : ℝ≥0∞) ^ 80) ^ 2 * (6 * ((2^160)⁻¹ + d + (2^168)⁻¹)) := by
    rw [← pow_mul, show 80 * 2 = 160 from rfl, ← h160, ← h168]
    ring
  rw [coeffAt, Parallel.Qrpm.portRateAt, e, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    Grades.rpow_inv_two_sq, mul_assoc 6]

/-- The depth amplitude split as the hidden search, the switch allowance and the fresh bank. -/
theorem depth_split (d : ℝ≥0∞) (m q : ℕ) :
    coeffAt d * q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) / 2^80 =
      17 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2^80 + (2^25)⁻¹ * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) / 2^80 +
        6 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * Parallel.Qrpm.portRateAt d := by
  have h : (2 : ℝ≥0∞) ^ 80 * (2^80)⁻¹ = 1 := ENNReal.mul_inv_cancel (by positivity) (by finiteness)
  rw [coeffAt_eq]
  simp only [div_eq_mul_inv]
  calc _ = 17 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (2^80)⁻¹ +
        (2^25)⁻¹ * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * (2^80)⁻¹ +
        6 * (q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * Parallel.Qrpm.portRateAt d * (2^80 * (2^80)⁻¹) := by
        ring
    _ = _ := by rw [h, mul_one]

/-! ### Monotonicity -/

theorem coeffAt_mono {d d' : ℝ≥0∞} (h : d ≤ d') : coeffAt d ≤ coeffAt d' := by
  unfold coeffAt
  gcongr

theorem ampAt_mono (p : Profile) {n n' m q m' q' : ℕ} {d d' : ℝ≥0∞} (hn : n ≤ n')
    (hw : m * q ≤ m' * q') (hq : q ≤ q') (hd : d ≤ d') : ampAt p n m q d ≤ ampAt p n' m' q' d' := by
  have hr := depth_root_mono hw hq
  have hl : ((m * q * limit p : ℕ) : ℝ≥0∞) ≤ (m' * q' * limit p : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hw
  have hn' : (n : ℝ≥0∞) ≤ n' := by exact_mod_cast hn
  unfold ampAt
  rw [mul_assoc (coeffAt d), mul_assoc (coeffAt d')]
  gcongr
  exact coeffAt_mono hd

theorem rawAt_mono_price (p : Profile) (n B m q : ℕ) {d d' : ℝ≥0∞} (hd : d ≤ d') :
    rawAt p n B m q d ≤ rawAt p n B m q d' := by
  unfold rawAt
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact pow_le_pow_left' (ampAt_mono p le_rfl le_rfl le_rfl hd) 2

/-- **Clipped monotonicity** in the population, the cap, work at no smaller depth and the price,
across both guards. -/
theorem curveAt_mono (p : Profile) {n n' B B' m q m' q' : ℕ} {d d' : ℝ≥0∞} (hn : n ≤ n')
    (hw : m * q ≤ m' * q') (hq : q ≤ q') (hd : d ≤ d') :
    min 1 (rawAt p n B m q d) ≤ min 1 (rawAt p n' B' m' q' d') := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; rw [rawAt_zero, min_eq_right zero_le]; exact zero_le
  by_cases hr : n' ≤ 2^40 ∧ m' * q' ≤ 2^151
  · rw [rawAt_of_range p B d h0 (hn.trans hr.1) (hw.trans hr.2),
      rawAt_of_range p B' d' (h0.trans_le hn) hr.1 hr.2]
    exact min_le_min le_rfl (pow_le_pow_left' (ampAt_mono p hn hw hq hd) 2)
  · have : rawAt p n' B' m' q' d' = 1 := by
      rcases not_and_or.1 hr with h | h
      · exact rawAt_users p B' m' q' d' (not_le.1 h)
      · exact rawAt_work p B' d' (h0.trans_le hn) (not_le.1 h)
    rw [this, min_self]
    exact min_le_left _ _

theorem curve_le_one (p : Profile) (n B m q : ℕ) : curve p n B m q ≤ 1 := min_le_left _ _

theorem curve_zero (p : Profile) (B m q : ℕ) : curve p 0 B m q = 0 := by
  rw [curve, raw, rawAt_zero, min_eq_right zero_le]

theorem curve_users (p : Profile) {n : ℕ} (B m q : ℕ) (hn : 2^40 < n) : curve p n B m q = 1 := by
  rw [curve, raw, rawAt_users p B m q _ hn, min_self]

theorem curve_work (p : Profile) {n m q : ℕ} (B : ℕ) (h0 : 0 < n) (hw : 2^151 < m * q) :
    curve p n B m q = 1 := by
  rw [curve, raw, rawAt_work p B _ h0 hw, min_self]

theorem curve_mono (p : Profile) (n B : ℕ) {m q m' q' : ℕ} (hw : m * q ≤ m' * q') (hq : q ≤ q') :
    curve p n B m q ≤ curve p n B m' q' :=
  curveAt_mono p le_rfl hw hq le_rfl

/-- Monotone in the signing cap below `2^40` keys (budget weakening). -/
theorem curve_mono_cap (p : Profile) {n B B' : ℕ} (m q : ℕ) (hn : n ≤ 2^40) (hB : B ≤ B') :
    curve p n B m q ≤ curve p n B' m q :=
  curveAt_mono p le_rfl le_rfl le_rfl (certPrice_mono p hn hB)

/-- In slots: widening a mode's width at no smaller depth. -/
theorem slots_mul_le (mode : Mode) {P q P' q' : ℕ} (hw : P * q ≤ P' * q') :
    Parallel.Qrpm.slots mode P * q ≤ Parallel.Qrpm.slots mode P' * q' := by
  cases mode
  · exact hw
  · simp only [Parallel.Qrpm.slots, Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hw

theorem curve_mono_width (p : Profile) (n B : ℕ) (mode : Mode) {P q P' q' : ℕ}
    (hw : P * q ≤ P' * q') (hq : q ≤ q') :
    curve p n B (Parallel.Qrpm.slots mode P) q ≤ curve p n B (Parallel.Qrpm.slots mode P') q' :=
  curve_mono p n B (slots_mul_le mode hw) hq

/-- Any price below the certified price gives a bound below the curve. -/
theorem le_curve_of_price (p : Profile) (n B m q : ℕ) {d : ℝ≥0∞} (hd : d ≤ certPrice p n B) :
    min 1 (rawAt p n B m q d) ≤ curve p n B m q :=
  min_le_min le_rfl (rawAt_mono_price p n B m q hd)

/-- The refined curve at the exact forecast minimum `d★` lies below the certified curve. -/
theorem forecast_le_curve (p : Profile) (n B m q : ℕ) :
    min 1 (rawAt p n B m q (forecastPrice p n B)) ≤ curve p n B m q :=
  le_curve_of_price p n B m q (forecastPrice_le_certPrice p n B)

end
end leanSphincs.QuantumGame.Multi.Qrpm
