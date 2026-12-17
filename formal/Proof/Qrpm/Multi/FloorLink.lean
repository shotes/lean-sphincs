module

public import Proof.Qrpm.Multi.Floor
public import Proof.Qrpm.Multi.CutLoad
public import Proof.Qrpm.Multi.Skeleton
public import Proof.Qrpm.Multi.TrialHits

@[expose] public section

/-!
# The concrete joint costs fit the ledger's ceilings

The probability bounds proved on the common world use the exact Keccak cardinals and the actual
index sets; the ledger (`Floor`) uses dyadic constants and the count majorants
`roundBound n`, `trialBound n`, `labelBound n`. For every number of users:

* `hwCost_le_hwCeiling`: the structural pair cost `hwCost n R` (`StructuralPair`) is at most
  `hwCeiling n R`, via `|X| = 2^1088` and `meetCost ≤ 2^-1024 + 5 · 2^-1087`;
* `digestCost_le`: the global digest load `digestCost n` is at most
  `D₀² 2^-1087 + occCost D₀` at `D₀ = labelBound n`;
* `cutCost_le_cutCeiling`: the joint cut `cutCost p n` (`CutLoad`) is at most
  `cutCeiling n (roundBound n) (labelBound n)`;
* `sepCost_le_sepCeiling`: the separation cost of the static rows (`Skeleton`) is at most
  `sepCeiling (roundBound n + trialBound n)`; `goodF_cost_le`: the whole joint skeleton bound of
  `avg_not_goodF_le` is at most `(R² + R N) 2^-1088 + E_sep (R + N)` at the majorants;
* `surcharge_eq`, `digK'_eq`: the trial surcharge `1024 N L u` and the global `DigK'` bound
  `n² 2^-557 = N D₀ 2^-1087` (`TrialHits`) are the corresponding `bookCost` summands.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open leanSphincs.QuantumGame.Qrpm leanSphincs.QuantumGame.Qrpm.Load
open Model Spec Private QuantumBridge Keccak Paths Finset
open scoped ENNReal

noncomputable section

set_option exponentiation.threshold 600

theorem card_X_eq : (Fintype.card X : ℝ≥0∞) = 2 ^ 1088 := by
  rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]

theorem card_Z_eq : (Fintype.card Z : ℝ≥0∞) = 2 ^ 512 := by
  rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]

/-- `Skeleton.rateCost X Z ≤ 2^-1087`, free of the scheme parameters. -/
theorem rateCost_le' : Skeleton.rateCost X Z ≤ ((2 : ℝ≥0∞) ^ 1087)⁻¹ :=
  @SkeletonMixed.rateCost_le Profile.standard.params

/-- `meetCost ≤ 2^-1024 + 5 · 2^-1087`. -/
theorem meetCost_le_ceiling :
    meetCost X Z ≤ ((2 : ℝ≥0∞) ^ 1024)⁻¹ + 5 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
  have h : meetCost X Z = ((Fintype.card Z : ℝ≥0∞) ^ 2)⁻¹ + 5 * Skeleton.rateCost X Z := rfl
  rw [h, card_Z_eq, ← pow_mul]
  gcongr
  exact rateCost_le'

/-- **The structural pair cost fits its ceiling**, for all `n` and `R`. -/
theorem hwCost_le_hwCeiling (n R : ℕ) : hwCost n R ≤ hwCeiling n R := by
  unfold hwCost hwCeiling
  rw [card_X_eq, ← mul_assoc, ← mul_assoc ((n : ℝ≥0∞) * 2 ^ 640)]
  gcongr
  exact meetCost_le_ceiling

/-- **The global digest load fits its ceiling** at `D₀ = labelBound n`. -/
theorem digestCost_le_ceiling (n : ℕ) :
    digestCost n ≤ ((labelBound n : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1087)⁻¹ +
      occCost (labelBound n) :=
  le_rfl

/-- **The joint cut fits its ceiling**, for all `n`. -/
theorem cutCost_le_cutCeiling (p : Profile) (n : ℕ) :
    cutCost p n ≤ cutCeiling n (roundBound n) (labelBound n) := by
  unfold cutCost cutCeiling
  rw [add_assoc _ (_ ^ 2 * _)]
  gcongr
  · exact (hwCost_le_hwCeiling n _).trans (hwCeiling_mono le_rfl (card_rows_le p n))
  · exact digestCost_le_ceiling n

theorem card_forest_le_bounds (p : Profile) (n : ℕ) :
    Fintype.card (Fin n × @SkeletonMixed.Idx p.params) ≤ roundBound n + trialBound n :=
  (card_forest_le p n).trans_eq (by unfold roundBound trialBound; ring)

/-- **The separation cost fits its ceiling**, for all `n`. -/
theorem sepCost_le_sepCeiling (p : Profile) (n : ℕ) :
    sepCost (Fin n × @SkeletonMixed.Idx p.params) ≤ sepCeiling (roundBound n + trialBound n) := by
  have hI : (Fintype.card (Fin n × @SkeletonMixed.Idx p.params) : ℝ≥0∞) ≤
      ((roundBound n + trialBound n : ℕ) : ℝ≥0∞) := by exact_mod_cast card_forest_le_bounds p n
  have hr := rateCost_le'
  have e1 : Fintype.card (Option (Fin n × @SkeletonMixed.Idx p.params)) =
      Fintype.card (Fin n × @SkeletonMixed.Idx p.params) + 1 := Fintype.card_option
  have e2 : Fintype.card ((Fin n × @SkeletonMixed.Idx p.params) ×
      Option (Fin n × @SkeletonMixed.Idx p.params)) =
      Fintype.card (Fin n × @SkeletonMixed.Idx p.params) *
        (Fintype.card (Fin n × @SkeletonMixed.Idx p.params) + 1) := by
    rw [Fintype.card_prod (Fin n × _), e1]
  unfold sepCost sepCeiling
  rw [e1, e2, card_Z_eq, Nat.cast_mul, Nat.cast_add_one, ← add_assoc]
  gcongr

/-- **The joint skeleton bound fits its ceiling**: `R² / |X| + N R / |X| + sepCost` at the
actual rows is at most `(R² + R N) 2^-1088 + E_sep (R + N)` at the majorants. -/
theorem goodF_cost_le (p : Profile) (n : ℕ) :
    (Fintype.card (Fin n × @Round p.params) : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (n * #(@FixedTrial.trials p.params) : ℕ) *
          (Fintype.card (Fin n × @Round p.params) * (Fintype.card X : ℝ≥0∞)⁻¹) +
        sepCost (Fin n × @SkeletonMixed.Idx p.params) ≤
      (((roundBound n : ℕ) : ℝ≥0∞) ^ 2 + (roundBound n : ℕ) * (trialBound n : ℕ)) *
          ((2 : ℝ≥0∞) ^ 1088)⁻¹ + sepCeiling (roundBound n + trialBound n) := by
  have hR : (Fintype.card (Fin n × @Round p.params) : ℝ≥0∞) ≤ (roundBound n : ℕ) := by
    exact_mod_cast card_rows_le p n
  have hN : ((n * #(@FixedTrial.trials p.params) : ℕ) : ℝ≥0∞) ≤ (trialBound n : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left n (card_trials_le p)
  rw [card_X_eq]
  calc _ ≤ ((roundBound n : ℕ) : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 1088)⁻¹ +
        (trialBound n : ℕ) * ((roundBound n : ℕ) * ((2 : ℝ≥0∞) ^ 1088)⁻¹) +
        sepCeiling (roundBound n + trialBound n) := by
        gcongr
        exact sepCost_le_sepCeiling p n
    _ = _ := by ring

/-- **The trial surcharge** of `TrialHits.surcharge_le` is the `bookCost` summand `1024 N L u`. -/
theorem surcharge_eq (N' L : ℕ) :
    1024 * (N' : ℝ≥0∞) * ((L : ℝ≥0∞) / 2 ^ 160) = 1024 * N' * L * ((2 : ℝ≥0∞) ^ 160)⁻¹ := by
  rw [div_eq_mul_inv]; ring

/-- **The global `DigK'` bound** of `TrialHits` is the `bookCost` summand `N D₀ 2^-1087`. -/
theorem digK'_eq (n : ℕ) :
    (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 557)⁻¹ =
      ((trialBound n : ℕ) : ℝ≥0∞) * (labelBound n : ℕ) * ((2 : ℝ≥0∞) ^ 1087)⁻¹ := by
  unfold trialBound labelBound
  push_cast
  calc (n : ℝ≥0∞) ^ 2 * ((2 : ℝ≥0∞) ^ 557)⁻¹ =
        (n : ℝ≥0∞) ^ 2 * (2 ^ 530 * ((2 : ℝ≥0∞) ^ (530 + 557))⁻¹) := by rw [pow_mul_inv_pow]
    _ = _ := by
        rw [show (530 + 557 : ℕ) = 1087 from rfl, show (530 : ℕ) = 50 + 480 from rfl, pow_add]
        ring

end
end leanSphincs.QuantumGame.Multi.Qrpm
