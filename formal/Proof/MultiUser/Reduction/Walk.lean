module

public import Proof.MultiUser.Reduction.Land

@[expose] public section

/-!
# The walk of the randomizers: what it can lose

A signature tries the randomizers `R0, R0 + 1, R0 + 2, …` (`signDigestLoop`, at most
`digestAttemptLimit = 2 ^ 32` of them) until the index of a digest lands in the kept subtree. The
start `R0` is uniform.

* The candidates of the walk are different: `R + k ≠ R + k'` for `k ≠ k'` below `2 ^ digestBits`
  (`walk_ne`), in particular for the `2 ^ 32 < 2 ^ 160` attempts of the signer.
* `walkLoss q κ n R` bounds what the walk of `n` candidates from `R` loses when candidates are
  touched points (`κ` says what it meets at each candidate): 1 where the walk ends at a touched
  point, and the loss of the rest of the walk when the candidate does not land. A touched point
  that the walk passes costs nothing by itself, but the walk reaches the next candidate for sure.
  On average over the start the loss is at most the total cost `pullWeight` of the candidates
  (`average_walkLoss_le_pull`): every candidate of the walk is uniform, a point where the walk ends
  is met by one of the `1 / landProb` candidates that the walk tries on the average, and a point
  that the walk passes adds one candidate.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.MultiUser.Core

open Concrete Cover

variable [Params]

/-! ## The candidates of a walk are different -/

/-- **The candidates of a walk are different**: steps `k ≠ k'` below `2 ^ digestBits` reach
different randomizers. -/
theorem walk_ne (R : Randomness) {k k' : ℕ} (hk : k < 2 ^ digestBits) (hk' : k' < 2 ^ digestBits)
    (hne : k ≠ k') : R + (k : Randomness) ≠ R + (k' : Randomness) := fun h => by
  have h1 := congrArg BitVec.toNat (add_left_cancel h)
  rw [BitVec.natCast_eq_ofNat, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h1
  exact hne h1

/-- A walk does not come back to its start within `2 ^ digestBits` steps. -/
theorem walk_ne_start (R : Randomness) {k : ℕ} (hk0 : 0 < k) (hk : k < 2 ^ digestBits) :
    R + (k : Randomness) ≠ R := by
  have h := walk_ne R hk (Nat.two_pow_pos _) (Nat.pos_iff_ne_zero.mp hk0)
  rwa [Nat.cast_zero, add_zero] at h

/-- The candidates of the signer are different: steps `k ≠ k'` below `digestAttemptLimit`. -/
theorem walk_ne_of_lt_limit (R : Randomness) {k k' : ℕ} (hk : k < digestAttemptLimit)
    (hk' : k' < digestAttemptLimit) (hne : k ≠ k') :
    R + (k : Randomness) ≠ R + (k' : Randomness) :=
  walk_ne R (hk.trans digestAttemptLimit_lt) (hk'.trans digestAttemptLimit_lt) hne

/-- The candidate after `k + 1` steps is the candidate after `k` steps from the next start. -/
theorem walk_succ (R : Randomness) (k : ℕ) :
    R + ((k + 1 : ℕ) : Randomness) = R + 1 + (k : Randomness) := by
  rw [Nat.cast_add, Nat.cast_one]
  ring

/-! ## The loss of a walk -/

/-- **What a walk can lose** to the candidates that it meets: 1 where it ends at a point whose
digest call was answered; the loss of the rest of the walk where it passes such a point; at an
`ajar` point, 1 when the candidate lands, with probability `1 - q`, and otherwise the loss of the
rest; and, with the probability `q` that a new candidate does not land, the loss of the rest of the
walk. The next candidate is the randomizer plus one. -/
noncomputable def walkLoss (q : ℝ≥0∞) (κ : Randomness → Meet) : ℕ → Randomness → ℝ≥0∞
  | 0, _ => 0
  | n + 1, R =>
    match κ R with
    | .stop => 1
    | .pass => walkLoss q κ n (R + 1)
    | .ajar => (1 - q) + q * walkLoss q κ n (R + 1)
    | .free => q * walkLoss q κ n (R + 1)

/-- The loss depends on what the walk meets at its candidates only. -/
theorem walkLoss_congr (q : ℝ≥0∞) {κ κ' : Randomness → Meet} :
    ∀ (n : ℕ) (R : Randomness),
      (∀ j < n, κ (R + (j : Randomness)) = κ' (R + (j : Randomness))) →
      walkLoss q κ n R = walkLoss q κ' n R
  | 0, _, _ => rfl
  | n + 1, R, h => by
    have h0 : κ R = κ' R := by simpa using h 0 (Nat.succ_pos n)
    have hrest := walkLoss_congr q (κ := κ) (κ' := κ') n (R + 1) fun j hj => by
      have := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [walk_succ] at this
    rw [walkLoss, walkLoss, hrest, h0]

/-- A walk loses at most everything. -/
theorem walkLoss_le_one {q : ℝ≥0∞} (hq : q ≤ 1) (κ : Randomness → Meet) :
    ∀ (n : ℕ) (R : Randomness), walkLoss q κ n R ≤ 1
  | 0, _ => by
    rw [walkLoss]
    exact bot_le
  | n + 1, R => by
    have ih := walkLoss_le_one hq κ n (R + 1)
    rw [walkLoss]
    cases κ R with
    | stop => exact le_rfl
    | pass => exact ih
    | ajar =>
      calc (1 - q) + q * walkLoss q κ n (R + 1) ≤ (1 - q) + q * 1 :=
            add_le_add le_rfl (mul_le_mul' le_rfl ih)
        _ = 1 := by rw [mul_one, tsub_add_cancel_of_le hq]
    | free =>
      calc q * walkLoss q κ n (R + 1) ≤ 1 * 1 := mul_le_mul' hq ih
        _ = 1 := one_mul 1

/-- What a candidate weighs in the loss of a walk whose candidates land with probability `P`. -/
noncomputable def Meet.weight (P : ℝ≥0∞) : Meet → ℝ≥0∞
  | .stop => 1
  | .pass => P
  | .ajar => P
  | .free => 0

/-- The loss of a walk is the weight of its candidate and, with the probability not to land,
the loss of the rest. -/
theorem walkLoss_succ_le {P : ℝ≥0∞} (hP1 : P ≤ 1) (κ : Randomness → Meet) (n : ℕ)
    (R : Randomness) :
    walkLoss (1 - P) κ (n + 1) R ≤ (κ R).weight P + (1 - P) * walkLoss (1 - P) κ n (R + 1) := by
  have hle := walkLoss_le_one (tsub_le_self : 1 - P ≤ 1) κ n (R + 1)
  rw [walkLoss]
  cases κ R with
  | stop => exact le_self_add
  | pass =>
    calc walkLoss (1 - P) κ n (R + 1)
        = P * walkLoss (1 - P) κ n (R + 1) + (1 - P) * walkLoss (1 - P) κ n (R + 1) := by
          rw [← add_mul, add_tsub_cancel_of_le hP1, one_mul]
      _ ≤ P * 1 + (1 - P) * walkLoss (1 - P) κ n (R + 1) :=
          add_le_add (mul_le_mul' le_rfl hle) le_rfl
      _ = _ := by rw [mul_one]; rfl
  | ajar =>
    refine le_of_eq ?_
    rw [ENNReal.sub_sub_cancel one_ne_top hP1]
    rfl
  | free =>
    refine le_of_eq ?_
    change _ = 0 + _
    rw [zero_add]

/-- **The loss of a walk, on average over its start**: the average weight of a candidate,
divided by the probability to land. -/
theorem average_walkLoss_le {P : ℝ≥0∞} (hP0 : P ≠ 0) (hP1 : P ≤ 1) (κ : Randomness → Meet)
    (n : ℕ) :
    average (fun R : Randomness => walkLoss (1 - P) κ n R) ≤
      average (fun R : Randomness => (κ R).weight P) / P := by
  have hPtop : P ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hP1
  induction n with
  | zero =>
    refine (average_le_of_le (c := 0) fun R => le_of_eq ?_).trans bot_le
    rw [walkLoss]
  | succ n ih =>
    have hshift : average (fun R : Randomness => walkLoss (1 - P) κ n (R + 1)) =
        average fun R : Randomness => walkLoss (1 - P) κ n R :=
      average_equiv (Equiv.addRight 1) _
    refine (average_mono fun R => walkLoss_succ_le hP1 κ n R).trans ?_
    rw [average_add, average_const_mul, hshift]
    calc average (fun R : Randomness => (κ R).weight P) +
          (1 - P) * average (fun R : Randomness => walkLoss (1 - P) κ n R)
        ≤ average (fun R : Randomness => (κ R).weight P) +
          (1 - P) * (average (fun R : Randomness => (κ R).weight P) / P) :=
          add_le_add le_rfl (mul_le_mul' le_rfl ih)
      _ = P * (average (fun R : Randomness => (κ R).weight P) / P) +
          (1 - P) * (average (fun R : Randomness => (κ R).weight P) / P) := by
          rw [ENNReal.mul_div_cancel hP0 hPtop]
      _ = average (fun R : Randomness => (κ R).weight P) / P := by
          rw [← add_mul, add_tsub_cancel_of_le hP1, one_mul]

/-- The weight of a candidate, among the `2 ^ 160` starts and by the probability to land, is at
most what its point costs. -/
theorem weight_le_pullWeight (m : Meet) :
    m.weight landProb * (2 ^ 160 : ℝ≥0∞)⁻¹ * landProb⁻¹ ≤ pullWeight m := by
  have hP0 := landProb_ne_zero
  have hPt := landProb_ne_top
  have hpass : landProb * (2 ^ 160 : ℝ≥0∞)⁻¹ * landProb⁻¹ = 1 / 2 ^ 160 := by
    rw [mul_right_comm, ENNReal.mul_inv_cancel hP0 hPt, one_mul, one_div]
  cases m with
  | stop =>
    refine le_of_eq ?_
    change 1 * (2 ^ 160 : ℝ≥0∞)⁻¹ * landProb⁻¹ = pullRate
    unfold pullRate
    rw [div_eq_mul_inv, div_eq_mul_inv]
  | pass => exact le_of_eq hpass
  | ajar =>
    refine (le_of_eq hpass).trans ?_
    change (1 : ℝ≥0∞) / 2 ^ 160 ≤ 2 / 2 ^ 160
    exact ENNReal.div_le_div_right (by norm_num) _
  | free =>
    change 0 * (2 ^ 160 : ℝ≥0∞)⁻¹ * landProb⁻¹ ≤ _
    rw [zero_mul, zero_mul]
    exact bot_le

/-- There are `2 ^ 160` randomizers. -/
theorem card_randomness : Fintype.card Randomness = 2 ^ 160 := by
  rw [Fintype.card_bitVec, digestBits_eq]

/-- **The loss of a walk, on average over its start, is at most the cost of the points of its
candidates.** -/
theorem average_walkLoss_le_pull (κ : Randomness → Meet) (n : ℕ) :
    average (fun R : Randomness => walkLoss (1 - landProb) κ n R) ≤
      ∑ R : Randomness, pullWeight (κ R) := by
  refine (average_walkLoss_le landProb_ne_zero landProb_le_one κ n).trans ?_
  unfold average
  rw [card_randomness, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, div_eq_mul_inv,
    Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun R _ => weight_le_pullWeight (κ R)

end leanSphincs.MultiUser.Core

end
