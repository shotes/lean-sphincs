module

public import Proof.MultiUser.Transfer
public import Proof.Own.Verify
public import Proof.MultiUser.Reduction.Count
public import Proof.MultiUser.Reduction.ForgeryBound
public import Proof.MultiUser.Cover.Users
public import Proof.MultiUser.Parameters.H30

@[expose] public section

/-!
# From the bound to bits

`forgeryBound` is a bound for every number `qH` of hash calls. For `qH ≥ 1` it is at most
`qH · hashLoss` (`forgeryBound_le_mul`), where `hashLoss ν hashes c` is a rational number: the
bound at `2^ν` users, keys with at most `hashes` hashes and largest covered fraction at most `c`,
with the terms of the pairs of users that do not grow with `qH` counted as if they did. A bound
`c` gives `bits` bits among `2^ν` users (`GivesBits`) when `hashLoss + 2^-200 ≤ 2^-bits`, a
comparison of two rational numbers that the kernel decides by evaluation. The room `2^-200` takes
the loss `usersCalls² / 2^509` of the transfer from the random oracles to the permutation.

`harith_of_givesBits` turns `GivesBits` into the hypothesis `harith` of
`stronglyUnforgeable_signMode_of_muRom_accept` for either profile, with
`ε n q' = forgeryBound n (q' + verifierHashCalls) hashCount c`: below `q = 2^bits` the transfer
loss is at most `q · 2^-200`, and from `q = 2^bits` on the bound `q · 2^-bits` is at least `1`.
It uses crude bounds on the costs of the two profiles, decided by evaluation: key generation at
most `2^30` permutation calls, a signature at most `2^35`, a verification at most `2^12`.

The bits for the two profiles at `2^10, 2^20, 2^30, 2^40` users, from the certificates of
`Parameters/H30.lean`, are `harith_standard_users{10,20,30,40}` (154, 148, 144, 140 bits) and
`harith_automated_users{10,20,30,40}` (155, 151, 147, 144 bits); the bounds on `coverMax` for
every number of users up to `2^ν` are `coverMax_standard_users{…}` and `coverMax_automated_users{…}`.
The term `6 / 2^160 ≈ 2^-157.4` per hash call of `forgeryBound` caps the bits even for one user.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.Rpm.Cost

/-! ## The loss of one hash call -/

/-- The numerator over `2^320` of the terms of `hashLoss` other than `c`: `6 / 2^160`,
`2 · 2^ν / 2^256`, and `C(2^ν, 2) · (1 / 2^256 + (2 hashes + 5) / 2^320)`. -/
def hashLossNum (ν hashes : ℕ) : ℕ :=
  6 * 2 ^ 160 + 2 * 2 ^ ν * 2 ^ 64 + 2 ^ ν * (2 ^ ν - 1) / 2 * (2 ^ 64 + 2 * hashes + 5)

/-- What one hash call gains at most among `2^ν` users whose keys have at most `hashes` hashes,
when the largest covered fraction is at most `c`:

  `c + 6 / 2^160 + 2 N / 2^256 + N (N - 1) / 2 · (1 / 2^256 + (2 hashes + 5) / 2^320)`
  for `N = 2^ν`. -/
def hashLoss (ν hashes : ℕ) (c : ℚ) : ℚ :=
  c + (hashLossNum ν hashes : ℚ) / 2 ^ 320

/-- The bound `c` on the largest covered fraction gives `bits` bits among `2^ν` users whose keys
have at most `hashes` hashes: `0 ≤ c` and `hashLoss + 2^-200 ≤ 2^-bits`. -/
def GivesBits (ν hashes : ℕ) (c : ℚ) (bits : ℕ) : Prop :=
  0 ≤ c ∧ hashLoss ν hashes c + 1 / 2 ^ 200 ≤ 1 / 2 ^ bits

instance (ν hashes : ℕ) (c : ℚ) (bits : ℕ) : Decidable (GivesBits ν hashes c bits) :=
  inferInstanceAs (Decidable (0 ≤ c ∧ hashLoss ν hashes c + 1 / 2 ^ 200 ≤ 1 / 2 ^ bits))

/-- `(2^a)⁻¹ = 2^b · (2^c)⁻¹` when `a + b = c`. -/
theorem inv_two_pow_eq (a b c : ℕ) (h : a + b = c) :
    ((2 : ℝ≥0∞) ^ a)⁻¹ = 2 ^ b * (2 ^ c)⁻¹ := by
  have h0 : ∀ k, (2 : ℝ≥0∞) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  have ht : ∀ k, (2 : ℝ≥0∞) ^ k ≠ ⊤ := fun k => pow_ne_top ofNat_ne_top
  rw [← h, pow_add, ENNReal.mul_inv (Or.inl (h0 a)) (Or.inl (ht a)), mul_left_comm,
    ENNReal.mul_inv_cancel (h0 b) (ht b), mul_one]

/-- `forgeryBound` over the common denominator `2^320`. -/
theorem forgeryBound_eq (N qH hashes : ℕ) (c : ℝ≥0∞) :
    forgeryBound N qH hashes c = qH * c +
      ((qH * (6 * 2 ^ 160 + 2 * N * 2 ^ 64) +
        N * (N - 1) / 2 * (2 ^ 64 + 2 * hashes + 1 + 4 * qH) : ℕ) : ℝ≥0∞) * (2 ^ 320)⁻¹ := by
  have e160 := inv_two_pow_eq 160 160 320 rfl
  have e256 := inv_two_pow_eq 256 64 320 rfl
  unfold forgeryBound
  set C := N * (N - 1) / 2
  simp only [div_eq_mul_inv, e160, e256, one_mul]
  push_cast
  ring

/-- `hashLoss` in `ℝ≥0∞`, over the denominator `2^320`. -/
theorem ofReal_hashLoss {ν hashes : ℕ} {c : ℚ} (hc : 0 ≤ c) :
    ENNReal.ofReal (hashLoss ν hashes c : ℝ) =
      ENNReal.ofReal (c : ℝ) + (hashLossNum ν hashes : ℝ≥0∞) * (2 ^ 320)⁻¹ := by
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  rw [hashLoss, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_add hc' (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv]

/-- **With at least one hash call, `forgeryBound` is at most `qH · hashLoss`**, for at most `2^ν`
users and keys with at most `hashes` hashes. -/
theorem forgeryBound_le_mul {ν hashes N qH h : ℕ} {c : ℚ} (hc : 0 ≤ c) (hq : 1 ≤ qH)
    (hN : N ≤ 2 ^ ν) (hh : h ≤ hashes) :
    forgeryBound N qH h (ENNReal.ofReal (c : ℝ)) ≤ qH * ENNReal.ofReal (hashLoss ν hashes c : ℝ) := by
  have hC : N * (N - 1) / 2 ≤ 2 ^ ν * (2 ^ ν - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hN (Nat.sub_le_sub_right hN 1))
  have a1 : 2 ^ 64 ≤ qH * 2 ^ 64 := Nat.le_mul_of_pos_left _ hq
  have a2 : h ≤ qH * hashes := hh.trans (Nat.le_mul_of_pos_left _ hq)
  have key : 2 ^ 64 + 2 * h + 1 + 4 * qH ≤ qH * (2 ^ 64 + 2 * hashes + 5) := by
    have e : qH * (2 ^ 64 + 2 * hashes + 5) = qH * 2 ^ 64 + 2 * (qH * hashes) + 5 * qH := by ring
    omega
  have hnat : qH * (6 * 2 ^ 160 + 2 * N * 2 ^ 64) +
      N * (N - 1) / 2 * (2 ^ 64 + 2 * h + 1 + 4 * qH) ≤ qH * hashLossNum ν hashes := by
    calc qH * (6 * 2 ^ 160 + 2 * N * 2 ^ 64) + N * (N - 1) / 2 * (2 ^ 64 + 2 * h + 1 + 4 * qH)
        ≤ qH * (6 * 2 ^ 160 + 2 * 2 ^ ν * 2 ^ 64) +
            2 ^ ν * (2 ^ ν - 1) / 2 * (qH * (2 ^ 64 + 2 * hashes + 5)) := by
          gcongr
      _ = qH * hashLossNum ν hashes := by unfold hashLossNum; ring
  rw [forgeryBound_eq, ofReal_hashLoss hc, mul_add (qH : ℝ≥0∞), ← mul_assoc (qH : ℝ≥0∞)]
  gcongr
  exact_mod_cast hnat

/-- `hashLoss` is nonnegative for `c ≥ 0`. -/
theorem hashLoss_nonneg {ν hashes : ℕ} {c : ℚ} (hc : 0 ≤ c) : 0 ≤ hashLoss ν hashes c := by
  unfold hashLoss
  positivity

/-- `GivesBits` in `ℝ≥0∞`. -/
theorem GivesBits.ennreal {ν hashes bits : ℕ} {c : ℚ} (hb : GivesBits ν hashes c bits) :
    ENNReal.ofReal (hashLoss ν hashes c : ℝ) + (2 ^ 200)⁻¹ ≤ (2 ^ bits)⁻¹ := by
  have hr := (Rat.cast_le (K := ℝ)).mpr hb.2
  simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] at hr
  have h0 : (0 : ℝ) ≤ (hashLoss ν hashes c : ℚ) := by exact_mod_cast hashLoss_nonneg hb.1
  have hpow : ∀ k : ℕ, ENNReal.ofReal (1 / 2 ^ k) = (2 ^ k)⁻¹ := fun k => by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  have := ENNReal.ofReal_le_ofReal hr
  rwa [ENNReal.ofReal_add h0 (by positivity), hpow, hpow] at this

/-! ## The costs of the two profiles -/

open Spec

/-- `keygenCost`, the bound on the permutation calls of key generation, is at most `2^30` for
either profile. -/
theorem keygenCost_profile_le (p : Profile) : @keygenCost p.params ≤ 2 ^ 30 := by
  cases p <;> decide +kernel

/-- `signCost`, the bound on the permutation calls of one signature, is at most `2^35` for either
profile. -/
theorem signCost_profile_le (p : Profile) : @signCost p.params ≤ 2 ^ 35 := by
  cases p <;> decide +kernel

/-- `verifierCost`, the bound on the permutation calls of one verification, is at most `2^12` for
either profile. -/
theorem verifierCost_profile_le (p : Profile) : @verifierCost p.params ≤ 2 ^ 12 := by
  cases p <;> decide +kernel

/-- `verifierHashCalls`, the bound on the hash calls of one verification, is `900` for either
profile. -/
theorem verifierHashCalls_profile (p : Profile) : @Security.verifierHashCalls p.params = 900 := by
  cases p
  · exact @Security.verifierHashCalls_h30 (Profile.params .standard) rfl rfl rfl rfl
  · exact @Security.verifierHashCalls_h30 (Profile.params .automated) rfl rfl rfl rfl

/-- `hashCount`, the count of the hashes of a key, is at most `2^62 + 2^58` for either profile. -/
theorem hashCount_profile_le (p : Profile) : @hashCount p.params ≤ 2 ^ 62 + 2 ^ 58 := by
  cases p
  · exact @hashCount_h30 (Profile.params .standard) rfl rfl rfl rfl rfl
  · exact @hashCount_h30 (Profile.params .automated) rfl rfl rfl rfl rfl

/-- The calls of `π` and `π⁻¹` of the game of `n ≤ M` users with `q' ≤ q` adversary calls, for
`q ≥ 1`: at most `q · (M · 2^30 + 1 + 2^35 + 2^12)`. -/
theorem usersCalls_profile_le (p : Profile) {n M q' q : ℕ} (hn : n ≤ M) (hq' : q' ≤ q)
    (hq : 1 ≤ q) : usersCalls p.params n q' ≤ q * (M * 2 ^ 30 + 1 + 2 ^ 35 + 2 ^ 12) := by
  have hK := keygenCost_profile_le p
  have hS := signCost_profile_le p
  have hV := verifierCost_profile_le p
  have h1 : n * @keygenCost p.params ≤ q * (M * 2 ^ 30) :=
    (Nat.mul_le_mul hn hK).trans (Nat.le_mul_of_pos_left _ hq)
  have h2 : @signCost p.params * q' ≤ q * 2 ^ 35 := by
    rw [mul_comm]; exact Nat.mul_le_mul hq' hS
  have h3 : @verifierCost p.params ≤ q * 2 ^ 12 := hV.trans (Nat.le_mul_of_pos_left _ hq)
  show n * @keygenCost p.params + (q' + @signCost p.params * q') + @verifierCost p.params ≤ _
  rw [mul_add, mul_add, mul_add, mul_one]
  omega

/-- Below `2^bits` adversary calls, the transfer loss `usersCalls² / 2^509` of at most `2^ν ≤ 2^40`
users is at most `q · 2^-200`, for `bits ≤ 160`. -/
theorem transferLoss_le (p : Profile) {ν bits n q' q : ℕ} (hν : ν ≤ 40) (hbits : bits ≤ 160)
    (hn : n ≤ 2 ^ ν) (hq' : q' ≤ q) (hq : 1 ≤ q) (hqb : q < 2 ^ bits) :
    ((usersCalls p.params n q' : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 ≤ q * (2 ^ 200)⁻¹ := by
  set W := 2 ^ ν * 2 ^ 30 + 1 + 2 ^ 35 + 2 ^ 12
  have hU := usersCalls_profile_le p hn hq' hq
  have hW : W ≤ 2 ^ 71 := by
    have : 2 ^ ν ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) hν
    simp only [W]
    omega
  have hB : 2 ^ bits ≤ 2 ^ 160 := Nat.pow_le_pow_right (by norm_num) hbits
  have hnat : usersCalls p.params n q' ^ 2 ≤ q * 2 ^ 309 := by
    calc usersCalls p.params n q' ^ 2 ≤ (q * W) ^ 2 := Nat.pow_le_pow_left hU 2
      _ = q * (q * W ^ 2) := by ring
      _ ≤ q * (2 ^ 160 * (2 ^ 71) ^ 2) := by
          gcongr
          exact hqb.le.trans hB
      _ = q * 2 ^ (160 + 71 * 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ q * 2 ^ 309 := by gcongr; omega
  have hcast : ((usersCalls p.params n q' : ℕ) : ℝ≥0∞) ^ 2 ≤ (q : ℝ≥0∞) * 2 ^ 309 := by
    exact_mod_cast hnat
  calc ((usersCalls p.params n q' : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509
      ≤ (q : ℝ≥0∞) * 2 ^ 309 / 2 ^ 509 := by gcongr
    _ = (q : ℝ≥0∞) * (2 ^ 200)⁻¹ := by
        rw [inv_two_pow_eq 200 309 509 rfl, div_eq_mul_inv, mul_assoc]

/-! ## The hypothesis of the transfer -/

/-- **From `GivesBits` to the hypothesis `harith` of `stronglyUnforgeable_signMode_of_muRom_accept`**
for either profile, at most `2^ν ≤ 2^40` users and `bits ≤ 160`, with
`ε n q' = forgeryBound n (q' + verifierHashCalls) hashCount c`. -/
theorem harith_of_givesBits (p : Profile) {ν bits : ℕ} {c : ℚ} (hν : ν ≤ 40) (hbits : bits ≤ 160)
    (hb : GivesBits ν (2 ^ 62 + 2 ^ 58) c bits) :
    ∀ n, 1 ≤ n → n ≤ 2 ^ ν → ∀ q, 920 ≤ q →
      min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls p.params) (@hashCount p.params)
          (ENNReal.ofReal (c : ℝ)) +
        ((usersCalls p.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  intro n _ hn q hq
  rw [← ENNReal.inv_pow]
  by_cases hqb : q < 2 ^ bits
  · refine min_le_right _ _ |>.trans ?_
    rw [verifierHashCalls_profile]
    have hF : forgeryBound n (q - 920 + 900) (@hashCount p.params) (ENNReal.ofReal (c : ℝ)) ≤
        q * ENNReal.ofReal (hashLoss ν (2 ^ 62 + 2 ^ 58) c : ℝ) := by
      refine (forgeryBound_le_mul hb.1 (by omega) hn (hashCount_profile_le p)).trans ?_
      gcongr
      omega
    have hT := transferLoss_le p hν hbits hn (Nat.sub_le q 920) (by omega) hqb
    calc _ ≤ q * ENNReal.ofReal (hashLoss ν (2 ^ 62 + 2 ^ 58) c : ℝ) + q * (2 ^ 200)⁻¹ :=
          add_le_add hF hT
      _ = q * (ENNReal.ofReal (hashLoss ν (2 ^ 62 + 2 ^ 58) c : ℝ) + (2 ^ 200)⁻¹) := by
          rw [mul_add]
      _ ≤ q * (2 ^ bits)⁻¹ := by gcongr; exact hb.ennreal
  · refine min_le_left _ _ |>.trans ?_
    have h2 : ((2 ^ bits : ℕ) : ℝ≥0∞) ≤ q := by exact_mod_cast not_lt.mp hqb
    rw [Nat.cast_pow, Nat.cast_ofNat] at h2
    calc (1 : ℝ≥0∞) = 2 ^ bits * (2 ^ bits)⁻¹ :=
          (ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (pow_ne_top ofNat_ne_top)).symm
      _ ≤ q * (2 ^ bits)⁻¹ := by gcongr

/-! ## The largest covered fraction for fewer users -/

open leanSphincs.MultiUser.Cover in
/-- **FORS among at most `2^ν` users**, from a table that lies above its moments and a
certificate for `2^ν` users (`Cover.Fors.coverMax_le`, `coverMax_mono_users`). -/
theorem Fors.coverMax_le_users {k a : ℕ} {table : List (List (ℕ × ℕ))}
    (htable : TableAbove (Cover.Fors.momentTable k a) table) {h b ν r : ℕ} {t : Tuning} {c : ℚ}
    (hc : Certificate table h b ν r t c) {n : ℕ} (hn : n ≤ 2 ^ ν) :
    coverMax (leanSphincs.MultiUser.Fors.Covers (k := k) (a := a)) h b n r ≤
      ENNReal.ofReal (c : ℝ) :=
  (coverMax_mono_users _ h b r hn).trans (Cover.Fors.coverMax_le htable hc)

/-! ## The two profiles

For each profile and `ν ∈ {10, 20, 30, 40}`: the bound on `coverMax` for every number of users up
to `2^ν` from the certificate of `Parameters/H30.lean`, and the hypothesis `harith` of
`stronglyUnforgeable_signMode_of_muRom_accept` with the largest number of bits that `GivesBits`
holds for at that bound (one more bit fails already for `c + 6 / 2^160`). -/

/-- The largest covered fraction of the standard profile (`h = 30`, `2^20` kept FORS instances,
`130687` signatures) among at most `2^10` users is at most `728 / 1000 / 2 ^ 154`. -/
theorem coverMax_standard_users10 : ∀ n, n ≤ 2 ^ 10 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 20 n 130687 ≤
      ENNReal.ofReal ((728 / 1000 / 2 ^ 154 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.standard_users10 hn

/-- The bound `728 / 1000 / 2 ^ 154` on the largest covered fraction gives 154 bits among
`2^10` users. -/
theorem givesBits_standard_users10 : GivesBits 10 (2 ^ 62 + 2 ^ 58) (728 / 1000 / 2 ^ 154) 154 := by
  decide +kernel

/-- **The hypothesis `harith` for the standard profile, at most `2^10` users: 154 bits.** -/
theorem harith_standard_users10 : ∀ n, 1 ≤ n → n ≤ 2 ^ 10 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.standard.params)
        (@hashCount Profile.standard.params) (ENNReal.ofReal ((728 / 1000 / 2 ^ 154 : ℚ) : ℝ)) +
      ((usersCalls Profile.standard.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 154 :=
  harith_of_givesBits Profile.standard (by norm_num) (by norm_num) givesBits_standard_users10

/-- The largest covered fraction of the standard profile (`h = 30`, `2^20` kept FORS instances,
`130687` signatures) among at most `2^20` users is at most `622 / 1000 / 2 ^ 148`. -/
theorem coverMax_standard_users20 : ∀ n, n ≤ 2 ^ 20 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 20 n 130687 ≤
      ENNReal.ofReal ((622 / 1000 / 2 ^ 148 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.standard_users20 hn

/-- The bound `622 / 1000 / 2 ^ 148` on the largest covered fraction gives 148 bits among
`2^20` users. -/
theorem givesBits_standard_users20 : GivesBits 20 (2 ^ 62 + 2 ^ 58) (622 / 1000 / 2 ^ 148) 148 := by
  decide +kernel

/-- **The hypothesis `harith` for the standard profile, at most `2^20` users: 148 bits.** -/
theorem harith_standard_users20 : ∀ n, 1 ≤ n → n ≤ 2 ^ 20 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.standard.params)
        (@hashCount Profile.standard.params) (ENNReal.ofReal ((622 / 1000 / 2 ^ 148 : ℚ) : ℝ)) +
      ((usersCalls Profile.standard.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 148 :=
  harith_of_givesBits Profile.standard (by norm_num) (by norm_num) givesBits_standard_users20

/-- The largest covered fraction of the standard profile (`h = 30`, `2^20` kept FORS instances,
`130687` signatures) among at most `2^30` users is at most `719 / 1000 / 2 ^ 144`. -/
theorem coverMax_standard_users30 : ∀ n, n ≤ 2 ^ 30 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 20 n 130687 ≤
      ENNReal.ofReal ((719 / 1000 / 2 ^ 144 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.standard_users30 hn

/-- The bound `719 / 1000 / 2 ^ 144` on the largest covered fraction gives 144 bits among
`2^30` users. -/
theorem givesBits_standard_users30 : GivesBits 30 (2 ^ 62 + 2 ^ 58) (719 / 1000 / 2 ^ 144) 144 := by
  decide +kernel

/-- **The hypothesis `harith` for the standard profile, at most `2^30` users: 144 bits.** -/
theorem harith_standard_users30 : ∀ n, 1 ≤ n → n ≤ 2 ^ 30 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.standard.params)
        (@hashCount Profile.standard.params) (ENNReal.ofReal ((719 / 1000 / 2 ^ 144 : ℚ) : ℝ)) +
      ((usersCalls Profile.standard.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 :=
  harith_of_givesBits Profile.standard (by norm_num) (by norm_num) givesBits_standard_users30

/-- The largest covered fraction of the standard profile (`h = 30`, `2^20` kept FORS instances,
`130687` signatures) among at most `2^40` users is at most `564 / 1000 / 2 ^ 140`. -/
theorem coverMax_standard_users40 : ∀ n, n ≤ 2 ^ 40 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 20 n 130687 ≤
      ENNReal.ofReal ((564 / 1000 / 2 ^ 140 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.standard_users40 hn

/-- The bound `564 / 1000 / 2 ^ 140` on the largest covered fraction gives 140 bits among
`2^40` users. -/
theorem givesBits_standard_users40 : GivesBits 40 (2 ^ 62 + 2 ^ 58) (564 / 1000 / 2 ^ 140) 140 := by
  decide +kernel

/-- **The hypothesis `harith` for the standard profile, at most `2^40` users: 140 bits.** -/
theorem harith_standard_users40 : ∀ n, 1 ≤ n → n ≤ 2 ^ 40 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.standard.params)
        (@hashCount Profile.standard.params) (ENNReal.ofReal ((564 / 1000 / 2 ^ 140 : ℚ) : ℝ)) +
      ((usersCalls Profile.standard.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 140 :=
  harith_of_givesBits Profile.standard (by norm_num) (by norm_num) givesBits_standard_users40

/-- The largest covered fraction of the automated profile (`h = 30`, `2^30` kept FORS instances,
`33981680` signatures) among at most `2^10` users is at most `680 / 1000 / 2 ^ 155`. -/
theorem coverMax_automated_users10 : ∀ n, n ≤ 2 ^ 10 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 30 n 33981680 ≤
      ENNReal.ofReal ((680 / 1000 / 2 ^ 155 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.automated_users10 hn

/-- The bound `680 / 1000 / 2 ^ 155` on the largest covered fraction gives 155 bits among
`2^10` users. -/
theorem givesBits_automated_users10 : GivesBits 10 (2 ^ 62 + 2 ^ 58) (680 / 1000 / 2 ^ 155) 155 := by
  decide +kernel

/-- **The hypothesis `harith` for the automated profile, at most `2^10` users: 155 bits.** -/
theorem harith_automated_users10 : ∀ n, 1 ≤ n → n ≤ 2 ^ 10 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.automated.params)
        (@hashCount Profile.automated.params) (ENNReal.ofReal ((680 / 1000 / 2 ^ 155 : ℚ) : ℝ)) +
      ((usersCalls Profile.automated.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 155 :=
  harith_of_givesBits Profile.automated (by norm_num) (by norm_num) givesBits_automated_users10

/-- The largest covered fraction of the automated profile (`h = 30`, `2^30` kept FORS instances,
`33981680` signatures) among at most `2^20` users is at most `710 / 1000 / 2 ^ 151`. -/
theorem coverMax_automated_users20 : ∀ n, n ≤ 2 ^ 20 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 30 n 33981680 ≤
      ENNReal.ofReal ((710 / 1000 / 2 ^ 151 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.automated_users20 hn

/-- The bound `710 / 1000 / 2 ^ 151` on the largest covered fraction gives 151 bits among
`2^20` users. -/
theorem givesBits_automated_users20 : GivesBits 20 (2 ^ 62 + 2 ^ 58) (710 / 1000 / 2 ^ 151) 151 := by
  decide +kernel

/-- **The hypothesis `harith` for the automated profile, at most `2^20` users: 151 bits.** -/
theorem harith_automated_users20 : ∀ n, 1 ≤ n → n ≤ 2 ^ 20 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.automated.params)
        (@hashCount Profile.automated.params) (ENNReal.ofReal ((710 / 1000 / 2 ^ 151 : ℚ) : ℝ)) +
      ((usersCalls Profile.automated.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 151 :=
  harith_of_givesBits Profile.automated (by norm_num) (by norm_num) givesBits_automated_users20

/-- The largest covered fraction of the automated profile (`h = 30`, `2^30` kept FORS instances,
`33981680` signatures) among at most `2^30` users is at most `595 / 1000 / 2 ^ 147`. -/
theorem coverMax_automated_users30 : ∀ n, n ≤ 2 ^ 30 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 30 n 33981680 ≤
      ENNReal.ofReal ((595 / 1000 / 2 ^ 147 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.automated_users30 hn

/-- The bound `595 / 1000 / 2 ^ 147` on the largest covered fraction gives 147 bits among
`2^30` users. -/
theorem givesBits_automated_users30 : GivesBits 30 (2 ^ 62 + 2 ^ 58) (595 / 1000 / 2 ^ 147) 147 := by
  decide +kernel

/-- **The hypothesis `harith` for the automated profile, at most `2^30` users: 147 bits.** -/
theorem harith_automated_users30 : ∀ n, 1 ≤ n → n ≤ 2 ^ 30 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.automated.params)
        (@hashCount Profile.automated.params) (ENNReal.ofReal ((595 / 1000 / 2 ^ 147 : ℚ) : ℝ)) +
      ((usersCalls Profile.automated.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 147 :=
  harith_of_givesBits Profile.automated (by norm_num) (by norm_num) givesBits_automated_users30

/-- The largest covered fraction of the automated profile (`h = 30`, `2^30` kept FORS instances,
`33981680` signatures) among at most `2^40` users is at most `807 / 1000 / 2 ^ 144`. -/
theorem coverMax_automated_users40 : ∀ n, n ≤ 2 ^ 40 →
    Cover.coverMax (leanSphincs.MultiUser.Fors.Covers (k := 17) (a := 10)) 30 30 n 33981680 ≤
      ENNReal.ofReal ((807 / 1000 / 2 ^ 144 : ℚ) : ℝ) :=
  fun _ hn => Fors.coverMax_le_users Cover.Fors.table_17_10_above Cover.Fors.automated_users40 hn

/-- The bound `807 / 1000 / 2 ^ 144` on the largest covered fraction gives 144 bits among
`2^40` users. -/
theorem givesBits_automated_users40 : GivesBits 40 (2 ^ 62 + 2 ^ 58) (807 / 1000 / 2 ^ 144) 144 := by
  decide +kernel

/-- **The hypothesis `harith` for the automated profile, at most `2^40` users: 144 bits.** -/
theorem harith_automated_users40 : ∀ n, 1 ≤ n → n ≤ 2 ^ 40 → ∀ q, 920 ≤ q →
    min 1 (forgeryBound n (q - 920 + @Security.verifierHashCalls Profile.automated.params)
        (@hashCount Profile.automated.params) (ENNReal.ofReal ((807 / 1000 / 2 ^ 144 : ℚ) : ℝ)) +
      ((usersCalls Profile.automated.params n (q - 920) : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509) ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 144 :=
  harith_of_givesBits Profile.automated (by norm_num) (by norm_num) givesBits_automated_users40

end leanSphincs.MultiUser.Core

end
