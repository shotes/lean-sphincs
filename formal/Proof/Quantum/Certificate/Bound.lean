module

public import Proof.Quantum.Certificate.FixedPow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Single-user FORS coverage certificate

`coverBinom B r = E[(1 - (1 - 2^-10)^M)^17]` for `M ~ Binomial(r, 1/B)`: the probability that a
fixed target selects a disclosed leaf in each of the seventeen 10-bit FORS trees of its kept instance
after `r` signatures spread uniformly over `B` instances. By the binomial theorem it is the 18-term
alternating sum of binomial probability generating function values
`(1 - (1 - (1 - 2^-10)^k) / B)^r` (`coverBinom_eq_pgf`). For `B = 2^β` with `10 · 17 + β ≤ 256`
(`β ≤ 86`) every base is a dyadic rational with denominator `2^256`, so `powLo`/`powHi` at 256 bits
bracket each term; the alternating sum is bounded above using the upper bound on the nine even and
the lower bound on the nine odd terms (`coverBinom_le_cert`), and below the other way round
(`cert_le_coverBinom`). The kernel then checks the resulting `Nat` inequalities for the two profiles
of `Scheme/Spec.lean` (fuel `26` and `17`), with `u = 2^-160`:

* automated (`B = 2^30 = 2^h`, `r = 33981680`): `coverBinom ∈ [1.5667, 1.5668] · u`;
* standard (`B = 2^20`, `r = 130687`): `2^20 / 2^30 · coverBinom ∈ [0.4241, 0.4242] · u`.
-/

namespace leanSphincs.Quantum.Certificate

open Finset

/-- `E[(1 - (1 - 2^-10)^M)^17]` for `M ~ Binomial(r, 1/B)`, written as the explicit binomial sum. -/
noncomputable def coverBinom (B r : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (1 / (B : ℝ)) ^ m * (1 - 1 / (B : ℝ)) ^ (r - m) *
    (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ m) ^ 17

/-- The binomial theorem twice: a binomial average of `(1 - x^M)^17` is an alternating sum of
probability generating function values. -/
theorem binom_pgf (x p : ℝ) (r : ℕ) :
    ∑ m ∈ range (r + 1), (r.choose m : ℝ) * p ^ m * (1 - p) ^ (r - m) * (1 - x ^ m) ^ 17 =
      ∑ k ∈ range 18, (-1 : ℝ) ^ k * (Nat.choose 17 k : ℝ) * (p * x ^ k + (1 - p)) ^ r := by
  have h1 : ∀ m : ℕ, (1 - x ^ m) ^ 17 =
      ∑ k ∈ range 18, (-1 : ℝ) ^ k * (Nat.choose 17 k : ℝ) * (x ^ k) ^ m := by
    intro m
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow, one_pow, mul_one, ← pow_mul, ← pow_mul, Nat.mul_comm m k]
    ring
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]
  ring

theorem coverBinom_eq_pgf (B r : ℕ) :
    coverBinom B r = ∑ k ∈ range 18, (-1 : ℝ) ^ k * (Nat.choose 17 k : ℝ) *
      (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / B) ^ r := by
  rw [coverBinom, binom_pgf]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  ring

/-- The numerator over `2^256` of the base `1 - (1 - (1 - 2^-10)^k) / 2^β`. -/
def baseNum (β k : ℕ) : ℕ :=
  (2 ^ β * 1024 ^ k - 1024 ^ k + 1023 ^ k) * 2 ^ (256 - (10 * k + β))

theorem baseNum_div (β k : ℕ) (h : 10 * k + β ≤ 256) :
    (baseNum β k : ℝ) / 2 ^ 256 = 1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / 2 ^ β := by
  have hle : 1024 ^ k ≤ 2 ^ β * 1024 ^ k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos β)
  have h2 : (2 : ℝ) ^ 256 = 2 ^ (256 - (10 * k + β)) * (2 ^ β * 1024 ^ k) := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hx : (1 - 1 / 2 ^ 10 : ℝ) ^ k = 1023 ^ k / 1024 ^ k := by
    rw [← div_pow]
    norm_num
  rw [baseNum, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle, h2, hx]
  push_cast
  field_simp
  ring

/-- Splitting an 18-term alternating sum into its even and odd parts. -/
theorem alt_sum_18 (g : ℕ → ℝ) :
    ∑ k ∈ range 18, (-1 : ℝ) ^ k * g k =
      ∑ j ∈ range 9, g (2 * j) - ∑ j ∈ range 9, g (2 * j + 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Certified upper bound, numerator over `2^256`, of the even terms. -/
def hiEven (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 17 (2 * j) * powHi 256 F (baseNum β (2 * j)) r

/-- Certified lower bound, numerator over `2^256`, of the odd terms. -/
def loOdd (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 17 (2 * j + 1) * powLo 256 F (baseNum β (2 * j + 1)) r

/-- Certified lower bound, numerator over `2^256`, of the even terms. -/
def loEven (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 17 (2 * j) * powLo 256 F (baseNum β (2 * j)) r

/-- Certified upper bound, numerator over `2^256`, of the odd terms. -/
def hiOdd (β r F : ℕ) : ℕ :=
  ∑ j ∈ range 9, Nat.choose 17 (2 * j + 1) * powHi 256 F (baseNum β (2 * j + 1)) r

/-- The term `(1 - (1 - (1 - 2^-10)^k) / 2^β)^r` scaled by `2^256`. -/
theorem term_eq (β r k : ℕ) (h : 10 * k + β ≤ 256) :
    (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / ((2 ^ β : ℕ) : ℝ)) ^ r =
      ((baseNum β k : ℝ) / 2 ^ 256) ^ r := by
  rw [baseNum_div β k h]
  push_cast
  rfl

theorem coverBinom_split (β r : ℕ) (hβ : β ≤ 86) :
    coverBinom (2 ^ β) r =
      (∑ j ∈ range 9, (Nat.choose 17 (2 * j) : ℝ) * ((baseNum β (2 * j) : ℝ) / 2 ^ 256) ^ r) -
      ∑ j ∈ range 9, (Nat.choose 17 (2 * j + 1) : ℝ) *
        ((baseNum β (2 * j + 1) : ℝ) / 2 ^ 256) ^ r := by
  rw [coverBinom_eq_pgf]
  simp_rw [mul_assoc]
  rw [alt_sum_18 (fun k => (Nat.choose 17 k : ℝ) *
    (1 - (1 - (1 - 1 / 2 ^ 10 : ℝ) ^ k) / ((2 ^ β : ℕ) : ℝ)) ^ r)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [term_eq β r (2 * j) (by simp at hj; omega)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [term_eq β r (2 * j + 1) (by simp at hj; omega)]

theorem coverBinom_le_cert (β r F : ℕ) (hβ : β ≤ 86) (hr : r < 2 ^ F) :
    coverBinom (2 ^ β) r ≤ ((hiEven β r F : ℝ) - loOdd β r F) / 2 ^ 256 := by
  have hD : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [coverBinom_split β r hβ, le_div_iff₀ hD, sub_mul, Finset.sum_mul, Finset.sum_mul, hiEven,
    loOdd]
  push_cast
  refine sub_le_sub (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_powHi 256 F _ r hr) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (powLo_le 256 F _ r hr) (by positivity)

theorem cert_le_coverBinom (β r F : ℕ) (hβ : β ≤ 86) (hr : r < 2 ^ F) :
    ((loEven β r F : ℝ) - hiOdd β r F) / 2 ^ 256 ≤ coverBinom (2 ^ β) r := by
  have hD : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [coverBinom_split β r hβ, div_le_iff₀ hD, sub_mul, Finset.sum_mul, Finset.sum_mul, loEven,
    hiOdd]
  push_cast
  refine sub_le_sub (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (powLo_le 256 F _ r hr) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_powHi 256 F _ r hr) (by positivity)

theorem upper_of_check {H L a d c : ℕ} (hd : 0 < d)
    (h : H * (d * 2 ^ c) ≤ a * 2 ^ 256 + L * (d * 2 ^ c)) :
    ((H : ℝ) - L) / 2 ^ 256 ≤ (a : ℝ) / d / 2 ^ c := by
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem lower_of_check {H L a d c : ℕ} (hd : 0 < d)
    (h : a * 2 ^ 256 + L * (d * 2 ^ c) ≤ H * (d * 2 ^ c)) :
    (a : ℝ) / d / 2 ^ c ≤ ((H : ℝ) - L) / 2 ^ 256 := by
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Automated profile: `B = 2^30` kept instances, `r = 33981680` signatures. -/
theorem automated_le : coverBinom (2 ^ 30) 33981680 ≤ 15668 / 10000 / 2 ^ 160 := by
  refine (coverBinom_le_cert 30 33981680 26 (by norm_num) (by norm_num)).trans ?_
  have h := upper_of_check (H := hiEven 30 33981680 26) (L := loOdd 30 33981680 26)
    (a := 15668) (d := 10000) (c := 160) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem automated_ge : 15667 / 10000 / 2 ^ 160 ≤ coverBinom (2 ^ 30) 33981680 := by
  refine le_trans ?_ (cert_le_coverBinom 30 33981680 26 (by norm_num) (by norm_num))
  have h := lower_of_check (H := loEven 30 33981680 26) (L := hiOdd 30 33981680 26)
    (a := 15667) (d := 10000) (c := 160) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem standard_coverBinom_le : coverBinom (2 ^ 20) 130687 ≤ 4242 / 10000 / 2 ^ 150 := by
  refine (coverBinom_le_cert 20 130687 17 (by norm_num) (by norm_num)).trans ?_
  have h := upper_of_check (H := hiEven 20 130687 17) (L := loOdd 20 130687 17)
    (a := 4242) (d := 10000) (c := 150) (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem standard_coverBinom_ge : 4241 / 10000 / 2 ^ 150 ≤ coverBinom (2 ^ 20) 130687 := by
  refine le_trans ?_ (cert_le_coverBinom 20 130687 17 (by norm_num) (by norm_num))
  have h := lower_of_check (H := loEven 20 130687 17) (L := hiOdd 20 130687 17)
    (a := 4241) (d := 10000) (c := 150) (by norm_num) (by decide +kernel)
  exact_mod_cast h

/-- Standard profile: `B = 2^20` kept instances out of `2^30`, `r = 130687` signatures. -/
theorem standard_le :
    (2 ^ 20 / 2 ^ 30 : ℝ) * coverBinom (2 ^ 20) 130687 ≤ 4242 / 10000 / 2 ^ 160 := by
  have h := mul_le_mul_of_nonneg_left standard_coverBinom_le
    (by positivity : (0 : ℝ) ≤ 2 ^ 20 / 2 ^ 30)
  refine h.trans_eq ?_
  norm_num

theorem standard_ge :
    4241 / 10000 / 2 ^ 160 ≤ (2 ^ 20 / 2 ^ 30 : ℝ) * coverBinom (2 ^ 20) 130687 := by
  have h := mul_le_mul_of_nonneg_left standard_coverBinom_ge
    (by positivity : (0 : ℝ) ≤ 2 ^ 20 / 2 ^ 30)
  refine le_of_eq_of_le ?_ h
  norm_num

end leanSphincs.Quantum.Certificate

end
