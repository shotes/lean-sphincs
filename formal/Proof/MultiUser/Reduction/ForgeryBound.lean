module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# The bound on forgeries among `N` users

`forgeryBound N qH hashes c` is the bound of the multi-user random-oracle proof among `N` users
whose keys have at most `hashes` hashes, for `qH` hash calls (the adversary's own and those of the
verification of its forgery), when the largest covered fraction among the `N` users is at most `c`.
It grows in each argument (`forgeryBound_mono`).

The constant `6 / 2^160` is paid per hash call even for one user, so the bound per hash call is at
least `6 / 2^160 ≈ 2^-157.4`, whatever `c` is.
-/

open scoped ENNReal

namespace leanSphincs.MultiUser.Core

/-- The bound among `N` users with `qH` hash calls, for keys with at most `hashes` hashes and a
largest covered fraction at most `c`:

* `qH · (c + 6 / 2^160 + 2 N / 2^256)`: per hash call, the largest covered fraction, `6 / 2^160`
  for the events on the 160-bit parts of the answers (randomizer walk, flag, encoding collision,
  guesses of hidden 160-bit values), and `2 N / 2^256` for guesses of the 256-bit seeds;
* `N (N - 1) / 2 · (1 / 2^256 + (2 hashes + 1 + 4 qH) / 2^320)`: per pair of users, equal seeds,
  and equal 160-bit parameters together with an equal second value. -/
noncomputable def forgeryBound (N qH hashes : ℕ) (c : ℝ≥0∞) : ℝ≥0∞ :=
  qH * (c + 6 / 2 ^ 160 + 2 * N / 2 ^ 256) +
    (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 256 + (2 * hashes + 1 + 4 * qH) / 2 ^ 320)

/-- `forgeryBound` grows in each of its arguments. -/
theorem forgeryBound_mono {N N' qH qH' hashes hashes' : ℕ} {c c' : ℝ≥0∞} (hN : N ≤ N')
    (hq : qH ≤ qH') (hh : hashes ≤ hashes') (hc : c ≤ c') :
    forgeryBound N qH hashes c ≤ forgeryBound N' qH' hashes' c' := by
  have h1 : (N : ℝ≥0∞) ≤ N' := by exact_mod_cast hN
  have h2 : (qH : ℝ≥0∞) ≤ qH' := by exact_mod_cast hq
  have h3 : (hashes : ℝ≥0∞) ≤ hashes' := by exact_mod_cast hh
  have h4 : ((N * (N - 1) / 2 : ℕ) : ℝ≥0∞) ≤ ((N' * (N' - 1) / 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul hN (Nat.sub_le_sub_right hN 1))
  unfold forgeryBound
  gcongr

/-- `forgeryBound` grows with the number of users. -/
theorem forgeryBound_mono_users {N N' : ℕ} (hN : N ≤ N') (qH hashes : ℕ) (c : ℝ≥0∞) :
    forgeryBound N qH hashes c ≤ forgeryBound N' qH hashes c :=
  forgeryBound_mono hN le_rfl le_rfl le_rfl

/-- `forgeryBound` grows with the number of hash calls. -/
theorem forgeryBound_mono_calls (N : ℕ) {qH qH' : ℕ} (hq : qH ≤ qH') (hashes : ℕ) (c : ℝ≥0∞) :
    forgeryBound N qH hashes c ≤ forgeryBound N qH' hashes c :=
  forgeryBound_mono le_rfl hq le_rfl le_rfl

/-- `forgeryBound` grows with the number of hashes of a key. -/
theorem forgeryBound_mono_hashes (N qH : ℕ) {hashes hashes' : ℕ} (hh : hashes ≤ hashes')
    (c : ℝ≥0∞) : forgeryBound N qH hashes c ≤ forgeryBound N qH hashes' c :=
  forgeryBound_mono le_rfl le_rfl hh le_rfl

/-- `forgeryBound` grows with the bound on the largest covered fraction. -/
theorem forgeryBound_mono_cover (N qH hashes : ℕ) {c c' : ℝ≥0∞} (hc : c ≤ c') :
    forgeryBound N qH hashes c ≤ forgeryBound N qH hashes c' :=
  forgeryBound_mono le_rfl le_rfl le_rfl hc

end leanSphincs.MultiUser.Core

end
