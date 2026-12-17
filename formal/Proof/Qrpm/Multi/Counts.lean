module

public import Proof.Qrpm.Assembly.SkeletonMixed
public import Proof.Qrpm.Assembly.MaskCost

@[expose] public section

/-!
# Structural and trial counts (multi-user QRPM)

The per-user counts are those of the scalar assembly, for both profiles:

* `card_position_le`: at most `2^61` positions (`Load.position_count_tight`);
* `card_round_le`: at most `2^64` rounds (`Load.round_count_tight`);
* `card_trials_le`: at most `2^31 · 2^19 = 2^50` honest WOTS+C trials per key vector
  (`FixedTrial.card_trials_le`).

For `n` users the structural rows `Fin n × Round` number at most `n · 2^64` (`card_rows_le`) and
the static rows `Fin n × (Round ⊕ trials)` of the joint forest at most `n · (2^64 + 2^50)`
(`card_idx_le`, `card_forest_le`); for `n ≤ 2^40` these are `≤ 2^104` and `≤ 2^105`
(`card_rows_le_pow`, `card_forest_le_pow`), the trials alone `≤ 2^90`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumBridge leanSphincs.Security Spec Finset

/-- **At most `2^61` structural positions**, for both profiles. -/
theorem card_position_le (p : Profile) : Fintype.card (@Position p.params) ≤ 2 ^ 61 :=
  Load.position_count_tight p

/-- **At most `2^64` structural rounds** (`≤ 7` per position). -/
theorem card_round_le (p : Profile) : Fintype.card (@Paths.Round p.params) ≤ 2 ^ 64 :=
  Load.round_count_tight p

/-- At most `2^50` honest trials (`2^31` active keys, `2^19` counters). -/
theorem card_trials_le (p : Profile) : #(@FixedTrial.trials p.params) ≤ 2 ^ 50 :=
  @FixedTrial.card_trials_le p.params (Qrom.Assembly.Commit.keyBound_profile_le p)

/-- The static rows of one user: rounds and trials. -/
theorem card_idx_le (p : Profile) :
    Fintype.card (@SkeletonMixed.Idx p.params) ≤ 2 ^ 64 + 2 ^ 50 := by
  let _ := p.params
  rw [Fintype.card_sum, Fintype.card_coe]
  exact Nat.add_le_add (card_round_le p) (card_trials_le p)

/-- `R = n · #Round ≤ n · 2^64`. -/
theorem card_rows_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × @Paths.Round p.params) ≤ n * 2 ^ 64 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul le_rfl (card_round_le p)

/-- `N = n · #trials ≤ n · 2^50`. -/
theorem card_trialRows_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × ↥(@FixedTrial.trials p.params)) ≤ n * 2 ^ 50 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul le_rfl (card_trials_le p)

/-- `I = R + N ≤ n · (2^64 + 2^50)`. -/
theorem card_forest_le (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × @SkeletonMixed.Idx p.params) ≤ n * (2 ^ 64 + 2 ^ 50) := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul le_rfl (card_idx_le p)

theorem card_rows_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × @Paths.Round p.params) ≤ 2 ^ 104 :=
  (card_rows_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans_eq (by norm_num))

theorem card_trialRows_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × ↥(@FixedTrial.trials p.params)) ≤ 2 ^ 90 :=
  (card_trialRows_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans_eq (by norm_num))

theorem card_forest_le_pow (p : Profile) {n : ℕ} (hn : n ≤ 2 ^ 40) :
    Fintype.card (Fin n × @SkeletonMixed.Idx p.params) ≤ 2 ^ 105 :=
  (card_forest_le p n).trans ((Nat.mul_le_mul hn le_rfl).trans (by norm_num))

end leanSphincs.QuantumGame.Multi.Qrpm
