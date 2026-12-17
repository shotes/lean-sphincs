module

public import Proof.Qrom.Multi.Pooled
public import Proof.Qrom.Multi.Separate
public import Proof.Qrom.Multi.Price

@[expose] public section

/-!
# Forecast rates and their starting values

For completed disclosures `d : Fin n → Multiset View` the fresh rate of one global layer is
`6 ε(d) = 6 (x + sup_u price (d u))` (`freshRate`): by owner uniqueness an address carries the
targets of at most one user. Both forecasts complete the same journal and are monotone payoffs, so
the abstract laws of `Tapes` (domination, memo, one stopped request, reserve form) apply to the
rate and to any monotone bank with the same completion.

At entry the journal is empty. The pooled forecast at `b = min B (n * 2^27)` starts at
`6 (x + poolPrice p n B)` (one stream; equal for `0 < n`); the separate forecast at `fun _ => s + 1`
starts at exactly `6 (x + sepPrice p n)`, the expected maximum over independent streams
(`coverMax`), not the maximum of expectations.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi

open Spec Security ForsPrice Quantum.Expectation Stopped StaticWave.Cut Base.Domination

section Rates

variable [Params] {n : ℕ}

/-- The largest price among the users' disclosures. -/
noncomputable def topPrice (d : Fin n → Multiset View) : ℝ≥0∞ := ⨆ u, price (d u)

theorem topPrice_mono : Monotone (topPrice (n := n)) :=
  fun _ _ h => iSup_mono fun u => price_mono _ _ (h u)

theorem topPrice_le_landing (d : Fin n → Multiset View) : topPrice d ≤ landing :=
  iSup_le fun _ => price_le_landing _

/-- The fresh rate `6 ε(d) = 6 (x + sup_u price (d u))`. -/
noncomputable def freshRate (x : ℝ≥0∞) (d : Fin n → Multiset View) : ℝ≥0∞ := 6 * (x + topPrice d)

theorem freshRate_mono (x : ℝ≥0∞) : Monotone (freshRate (n := n) x) :=
  fun _ _ h => by
    unfold freshRate
    gcongr
    exact topPrice_mono h

theorem expect_freshRate (T : Tapes n View) (r : T.Res) (d : Fin n → Multiset View) (x : ℝ≥0∞) :
    T.expect r d (freshRate x) = 6 * (x + T.expect r d topPrice) := by
  unfold freshRate
  rw [Tapes.expect_mul, Tapes.expect_add, Tapes.expect_const]

theorem topPrice_const_le (m : Multiset View) : topPrice (fun _ : Fin n => m) ≤ price m :=
  iSup_le fun _ => le_rfl

theorem topPrice_const (hn : 0 < n) (m : Multiset View) : topPrice (fun _ : Fin n => m) = price m :=
  le_antisymm (topPrice_const_le m) (le_iSup_of_le ⟨0, hn⟩ le_rfl)

theorem forecast_price_zero (b : ℕ) : forecast price 0 b = streamPrice b := by
  unfold forecast streamPrice disclosedOf
  simp only [zero_add]
  exact avg_eq_freshAvg _

/-- **Pooled start**: the pooled forecast of an empty journal is at most one stream. -/
theorem pooled_start (b : ℕ) : (Tapes.pooled n View).expect b 0 topPrice ≤ streamPrice b := by
  rw [pooled_expect, ← forecast_price_zero]
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  exact avg_mono fun _ => topPrice_const_le _

theorem pooled_start_eq (hn : 0 < n) (b : ℕ) :
    (Tapes.pooled n View).expect b 0 topPrice = streamPrice b := by
  rw [pooled_expect, ← forecast_price_zero]
  simp only [Pi.zero_apply, Finset.sum_const_zero, topPrice_const hn]

/-- **Separate start**: the separate forecast of an empty journal is `coverMax`. -/
theorem separate_start (s : ℕ) :
    (Tapes.separate n View).expect (fun _ => s + 1) 0 topPrice =
      MultiUser.Cover.coverMax (MultiUser.Fors.Covers (k := forsTrees) (a := forsHeight))
        totalHeight subtreeHeight n s := by
  rw [separate_expect, coverMax_eq, Nat.add_sub_cancel]
  unfold sepAvg topPrice
  simp only [eligibleViews, Pi.zero_apply, ite_self, zero_add]

end Rates

/-! ## Profile starting rates -/

variable {n : ℕ}

theorem pooled_start_price (p : Profile) (n B : ℕ) :
    @Tapes.expect n (@View p.params) _ (@Tapes.pooled n (@View p.params) _ _) (min B (n * 2^27)) 0
        (@topPrice p.params n) ≤ poolPrice p n B :=
  @pooled_start p.params n _

theorem separate_start_price (p : Profile) (n : ℕ) :
    @Tapes.expect n (@View p.params) _ (@Tapes.separate n (@View p.params) _ _) (fun _ => p.limit + 1) 0
        (@topPrice p.params n) = sepPrice p n := by
  cases p
  · exact @separate_start standardUsersKey n _
  · exact @separate_start automatedUsersKey n _

/-- **Pooled starting rate** at the residual total budget `min B (n * 2^27)`. -/
theorem pooled_start_rate (p : Profile) (n B : ℕ) (x : ℝ≥0∞) :
    @Tapes.expect n (@View p.params) _ (@Tapes.pooled n (@View p.params) _ _) (min B (n * 2^27)) 0
        (@freshRate p.params n x) ≤ 6 * (x + poolPrice p n B) := by
  rw [@expect_freshRate p.params]
  gcongr
  exact pooled_start_price p n B

/-- **Separate starting rate** at the residual vector `fun _ => s + 1`. -/
theorem separate_start_rate (p : Profile) (n : ℕ) (x : ℝ≥0∞) :
    @Tapes.expect n (@View p.params) _ (@Tapes.separate n (@View p.params) _ _) (fun _ => p.limit + 1) 0
        (@freshRate p.params n x) = 6 * (x + sepPrice p n) := by
  rw [@expect_freshRate p.params, separate_start_price]

end leanSphincs.QuantumGame.Multi
