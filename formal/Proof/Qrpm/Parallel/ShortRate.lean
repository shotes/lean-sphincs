module

public import Proof.Qrpm.Parallel.Cross
public import Proof.Qrpm.Assembly.EventFresh
public import Proof.Quantum.Read.Sqrt

@[expose] public section

/-!
# The port rates of the short shadow event

The fresh rates of the short shadow event `shadow7` are port specific:

* `shortH d = 2^-160 + price d`: a fresh `h` row, the structural fiber (`u = 2^-160`) and the
  covered rates (`price d`, landing included);
* `capFrac T = 2^16 (T + 1)^2 / 2^512`: a fresh `k` or `k'` row, with `T` a bound on each table of
  the union `union F D` (frozen rows included).

`shortRate T d = shortH d + capFrac T` is a common rate for all three ports. At ordinary
certificate grades, `T + 1 ≤ 2^156`:

* `capFrac_le`: `capFrac T ≤ 2^-184`; `capFrac_le_inv168` and `mul_capFrac_le`:
  `224 capFrac T ≤ 2^-168` (the three-group constant `2 · 112` of §5.4); for the enlarged
  interpolation, `T + 1 ≤ 2^158`: `capFrac_le_wide` (`2^-180`), `mul_capFrac_le_wide`,
  `capFrac_le_inv168_wide`; any ceiling: `capFrac_le_of`, `mul_capFrac_le_of`;
* `shortRate_le`: `shortRate T d ≤ shortCeil d = 2^-160 + price d + 2^-168`, the common upper
  fraction of the terminal keep-reads, with the additive fresh slack `2^-168`;
  `keepCost_shortCeil_le`: their keep cost stays below `2^-160 + price d + 2^-167`.
* `judgeCeil = 2^155 + 3 · 920` with `2^79 + (judgeCeil + 1) + 1 ≤ 2^156` (`judgeCeil_room`): the
  budget grade `2^155` plus the `3 · 920` verifier reads plus the fresh cell, over the `2^79`
  frozen rows, stays inside the port ceiling.
-/

open scoped ENNReal

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge

/-! ## The capacity fraction -/

/-- **The capacity port fraction** `c(T) = 2^16 (T + 1)^2 / 2^512`. -/
noncomputable def capFrac (T : ℕ) : ℝ≥0∞ :=
  (crossBound T : ℝ≥0∞) / 2 ^ 512

theorem capFrac_eq_div_card (T : ℕ) :
    capFrac T = (crossBound T : ℝ≥0∞) / Fintype.card KeccakCapacity := by
  rw [capFrac, card_keccakCapacity, Nat.cast_pow, Nat.cast_ofNat]

theorem capFrac_mono {T T' : ℕ} (h : T ≤ T') : capFrac T ≤ capFrac T' := by
  unfold capFrac crossBound
  gcongr

theorem capFrac_ne_top (T : ℕ) : capFrac T ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)

/-- `2^16 (T + 1)^2 2^e ≤ 2^512` for `T + 1 ≤ 2^k` and `16 + 2 k + e ≤ 512`. -/
theorem crossBound_mul_le_of {T k e : ℕ} (hT : T + 1 ≤ 2 ^ k) (he : 16 + 2 * k + e ≤ 512) :
    crossBound T * 2 ^ e ≤ 2 ^ 512 :=
  calc crossBound T * 2 ^ e = 2 ^ 16 * (T + 1) ^ 2 * 2 ^ e := rfl
    _ ≤ 2 ^ 16 * (2 ^ k) ^ 2 * 2 ^ e := by gcongr
    _ = 2 ^ (16 + 2 * k + e) := by rw [← pow_mul, ← pow_add, ← pow_add, mul_comm k 2]
    _ ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) he

/-- **The capacity fraction at any ceiling**: `T + 1 ≤ 2^k` and `16 + 2 k + e ≤ 512` give
`c(T) ≤ 2^-e`. -/
theorem capFrac_le_of {T k e : ℕ} (hT : T + 1 ≤ 2 ^ k) (he : 16 + 2 * k + e ≤ 512) :
    capFrac T ≤ (2 ^ e : ℝ≥0∞)⁻¹ := by
  have h : ((crossBound T : ℕ) : ℝ≥0∞) * 2 ^ e ≤ 2 ^ 512 := by
    exact_mod_cast crossBound_mul_le_of hT he
  rw [capFrac, ENNReal.div_le_iff (by positivity) (by simp), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact h

/-- **At ordinary certificate grades** `T + 1 ≤ 2^156`: `c(T) ≤ 2^-184`. -/
theorem capFrac_le {T : ℕ} (hT : T + 1 ≤ 2 ^ 156) : capFrac T ≤ (2 ^ 184 : ℝ≥0∞)⁻¹ :=
  capFrac_le_of hT (by norm_num)

/-- For the enlarged interpolation, `T + 1 ≤ 2^158`: `c(T) ≤ 2^-180`. -/
theorem capFrac_le_wide {T : ℕ} (hT : T + 1 ≤ 2 ^ 158) : capFrac T ≤ (2 ^ 180 : ℝ≥0∞)⁻¹ :=
  capFrac_le_of hT (by norm_num)

theorem inv_two_pow_le_inv_two_pow {a b : ℕ} (h : a ≤ b) :
    (2 ^ b : ℝ≥0∞)⁻¹ ≤ (2 ^ a : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) h)

theorem capFrac_le_inv168 {T : ℕ} (hT : T + 1 ≤ 2 ^ 156) : capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹ :=
  (capFrac_le hT).trans (inv_two_pow_le_inv_two_pow (by norm_num))

/-- `c ≤ 2^-e` with `e ≥ 176` gives `224 c ≤ 2^-168`. -/
theorem mul_capFrac_le_of {T e : ℕ} (hc : capFrac T ≤ (2 ^ e : ℝ≥0∞)⁻¹) (he : 176 ≤ e) :
    224 * capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹ := by
  refine (show 224 * capFrac T ≤ 224 * (2 ^ e : ℝ≥0∞)⁻¹ by gcongr).trans ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show (2 ^ (176 + k) : ℝ≥0∞) = 2 ^ 168 * 2 ^ (8 + k) by rw [← pow_add]; ring_nf,
    ENNReal.mul_inv (.inl (by positivity)) (.inl (by simp)), mul_left_comm]
  refine mul_le_of_le_one_right bot_le ?_
  rw [← div_eq_mul_inv, ENNReal.div_le_iff (by positivity) (by simp), one_mul, pow_add]
  calc (224 : ℝ≥0∞) ≤ 2 ^ 8 * 1 := by norm_num
    _ ≤ 2 ^ 8 * 2 ^ k := by gcongr; exact one_le_pow₀ (by norm_num)

/-- `c ≤ 2^-184` gives `224 c ≤ 2^-168`. -/
theorem mul_capFrac_le {T : ℕ} (hT : T + 1 ≤ 2 ^ 156) :
    224 * capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹ :=
  mul_capFrac_le_of (capFrac_le hT) (by norm_num)

/-- `224 c ≤ 2^-168` also for the enlarged interpolation, `T + 1 ≤ 2^158`. -/
theorem mul_capFrac_le_wide {T : ℕ} (hT : T + 1 ≤ 2 ^ 158) :
    224 * capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹ :=
  mul_capFrac_le_of (capFrac_le_wide hT) (by norm_num)

/-- `c ≤ 2^-168` at `T + 1 ≤ 2^158`. -/
theorem capFrac_le_inv168_wide {T : ℕ} (hT : T + 1 ≤ 2 ^ 158) :
    capFrac T ≤ (2 ^ 168 : ℝ≥0∞)⁻¹ :=
  (capFrac_le_wide hT).trans (inv_two_pow_le_inv_two_pow (by norm_num))

/-! ## The judge's ceiling -/

/-- The database grade of the terminal keep-reads: the budget grade `2^155` and `3 · 920`
verifier reads. -/
def judgeCeil : ℕ := 2 ^ 155 + 3 * 920

/-- Over the `2^79` frozen rows, one more fresh cell above `judgeCeil` stays below `2^156`. -/
theorem judgeCeil_room : 2 ^ 79 + (judgeCeil + 1) + 1 ≤ 2 ^ 156 := by
  unfold judgeCeil
  norm_num

/-! ## The `h` fraction and the common rate -/

variable [leanSphincs.Params]

/-- **The `h` port fraction** `u + price d`, `u = 2^-160`. -/
noncomputable def shortH (d : Multiset leanSphincs.Security.ForsPrice.View) : ℝ≥0∞ :=
  (2 ^ 160 : ℝ≥0∞)⁻¹ + leanSphincs.Security.ForsPrice.price d

/-- **A common rate of the three ports**: `u + price d + c(T)`. -/
noncomputable def shortRate (T : ℕ) (d : Multiset leanSphincs.Security.ForsPrice.View) : ℝ≥0∞ :=
  shortH d + capFrac T

/-- **The common upper fraction** at certificate grades: `u + price d + 2^-168`, the additive
fresh slack `2^-168`. -/
noncomputable def shortCeil (d : Multiset leanSphincs.Security.ForsPrice.View) : ℝ≥0∞ :=
  shortH d + (2 ^ 168 : ℝ≥0∞)⁻¹

variable {d : Multiset leanSphincs.Security.ForsPrice.View}

theorem shortH_ne_top (d : Multiset leanSphincs.Security.ForsPrice.View) : shortH d ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨by simp, leanSphincs.Security.ForsPrice.price_ne_top d⟩

theorem shortRate_ne_top (T : ℕ) (d : Multiset leanSphincs.Security.ForsPrice.View) :
    shortRate T d ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨shortH_ne_top d, capFrac_ne_top T⟩

theorem shortCeil_ne_top (d : Multiset leanSphincs.Security.ForsPrice.View) : shortCeil d ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨shortH_ne_top d, by simp⟩

theorem shortH_le_shortRate (T : ℕ) : shortH d ≤ shortRate T d := le_self_add

theorem capFrac_le_shortRate (T : ℕ) : capFrac T ≤ shortRate T d := le_add_self

theorem shortH_le_shortCeil : shortH d ≤ shortCeil d := le_self_add

theorem shortH_mono {d' : Multiset leanSphincs.Security.ForsPrice.View} (h : d ≤ d') :
    shortH d ≤ shortH d' :=
  add_le_add le_rfl (leanSphincs.Security.ForsPrice.price_mono _ _ h)

theorem shortCeil_mono {d' : Multiset leanSphincs.Security.ForsPrice.View} (h : d ≤ d') :
    shortCeil d ≤ shortCeil d' :=
  add_le_add (shortH_mono h) le_rfl

theorem shortRate_mono {T T' : ℕ} (hT : T ≤ T') : shortRate T d ≤ shortRate T' d :=
  add_le_add le_rfl (capFrac_mono hT)

/-- **The common rate at certificate grades** is below `u + price d + 2^-168`. -/
theorem shortRate_le {T : ℕ} (hT : T + 1 ≤ 2 ^ 156) : shortRate T d ≤ shortCeil d :=
  add_le_add le_rfl (capFrac_le_inv168 hT)

/-- **The keep cost of the terminal reads**: `keepCost (u + price d + 2^-168)` adds
`2/2^1088 + 2/2^512`, below a second `2^-168`. -/
theorem keepCost_shortCeil_le (d : Multiset leanSphincs.Security.ForsPrice.View) :
    keepCost KeccakRate KeccakCapacity (shortCeil d) ≤ shortH d + (2 ^ 167 : ℝ≥0∞)⁻¹ := by
  have h1 : 2 / (Fintype.card KeccakRate : ℝ≥0∞) ≤ (2 ^ 169 : ℝ≥0∞)⁻¹ := by
    rw [card_keccakRate, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_le_iff (by positivity)
      (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    calc (2 : ℝ≥0∞) * 2 ^ 169 = 2 ^ 170 := (pow_succ' 2 169).symm
      _ ≤ 2 ^ 1088 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h2 : 2 / (Fintype.card KeccakCapacity : ℝ≥0∞) ≤ (2 ^ 169 : ℝ≥0∞)⁻¹ := by
    rw [card_keccakCapacity, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_le_iff (by positivity)
      (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    calc (2 : ℝ≥0∞) * 2 ^ 169 = 2 ^ 170 := (pow_succ' 2 169).symm
      _ ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have e : (2 ^ 168 : ℝ≥0∞)⁻¹ + (2 ^ 169 : ℝ≥0∞)⁻¹ + (2 ^ 169 : ℝ≥0∞)⁻¹ =
      (2 ^ 167 : ℝ≥0∞)⁻¹ := by
    rw [add_assoc, ← two_mul, show (2 ^ 169 : ℝ≥0∞) = 2 * 2 ^ 168 by rw [← pow_succ'],
      ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ← two_mul,
      show (2 ^ 168 : ℝ≥0∞) = 2 * 2 ^ 167 by rw [← pow_succ'],
      ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  unfold keepCost shortCeil
  calc shortH d + (2 ^ 168 : ℝ≥0∞)⁻¹ + 2 / (Fintype.card KeccakRate : ℝ≥0∞) +
        2 / (Fintype.card KeccakCapacity : ℝ≥0∞)
      ≤ shortH d + (2 ^ 168 : ℝ≥0∞)⁻¹ + (2 ^ 169 : ℝ≥0∞)⁻¹ + (2 ^ 169 : ℝ≥0∞)⁻¹ := by
        gcongr
    _ = shortH d + (2 ^ 167 : ℝ≥0∞)⁻¹ := by rw [← e]; ring

end Quantum.Sponge.Short

end
