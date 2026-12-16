module

public import Proof.Transfer.BudgetsInEvent
public import Proof.Correctness.Numbers
public import Proof.Correctness.Transfer
public import Proof.Rpm.Keys
public import Proof.Spec.Main

@[expose] public section

/-! The correctness of the scheme of `Scheme/Spec.lean` for the two profiles: the correctness of the
proofs' scheme (`rpmScheme_correct`) with the numbers of each key, carried to `Scheme/Spec.lean`
(`Spec.correct_of_rpm`), with the budget moved into the event (`Transfer.correct_of_onPaths`). -/

namespace leanSphincs.Correctness

open Model Signing Rpm.Cost
open scoped ENNReal

/-- The signer of `Scheme/Spec.lean` fails with probability at most `q² / 2^436`. -/
theorem specScheme_correct (profile : Spec.Profile) :
    Correct (Spec.scheme profile) fun q ↦ (q : ℝ≥0∞) ^ 2 / 2 ^ 436 := by
  cases profile
  · let : Params := standardUsersKey
    -- key generation and one signature make fewer than `2^35` calls
    have hcosts : keygenCost + signCost ≤ 628_748 + 21_474_991_624 := by decide +kernel
    have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 10)⁻¹ := rfl
    have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
    have h := Spec.correct_of_rpm .standard
      (rpmScheme_correct ((2 : ℝ≥0∞)⁻¹ ^ 509)
        (by rw [hland]; exact landShare_pow_le)
        (by rw [henc]; exact rejectShare_pow_le))
    exact Transfer.correct_of_onPaths _ fun q hq1 adversary hq ↦
      (h q hq1 adversary hq).trans (bound_le_sq q _ hq1 (by omega))
  · let : Params := automatedUsersKey
    have hcosts : keygenCost + signCost ≤ 643_825_664 + 21_474_991_624 := by decide +kernel
    have hland : landFail = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
    have henc : encodeFail = rejectShare := by simp [encodeFail, rejectShare, codeWords]
    have h := Spec.correct_of_rpm .automated
      (rpmScheme_correct ((2 : ℝ≥0∞)⁻¹ ^ 509) (by rw [hland]; simp)
        (by rw [henc]; exact rejectShare_pow_le))
    exact Transfer.correct_of_onPaths _ fun q hq1 adversary hq ↦
      (h q hq1 adversary hq).trans (bound_le_sq q _ hq1 (by omega))

end leanSphincs.Correctness
