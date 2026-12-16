module

public import Proof.Transfer.BudgetsInEvent
public import Proof.Adaptive.Final

@[expose] public section

/-! The signing bound of the scheme of `Scheme/Spec.lean` for the two profiles: the certificate of
each key over `limit + 1` signatures (`certificateN_standard`, `certificateN_automated`) with the
assembly `Spec.signsWithin_of_certificateN`, with the budgets moved into the event
(`Transfer.signsWithin_of_onPaths`). -/

namespace leanSphincs.Signing

open Model Rpm.Cost
open scoped ENNReal

/-- The standard profile signs a message of the adversary's choice within 355,857 calls of `π`. -/
theorem specScheme_signsWithin_standard :
    SignsWithin (Spec.scheme .standard) (maxSignings := 130_687) (calls := 355_857)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_standard
  have h := Spec.signsWithin_of_certificateN .standard 278_050 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rw [show Spec.signFixed + 278_050 = 355_857 from by decide] at h
    exact Transfer.signsWithin_of_onPaths _ h
  all_goals
    have hland : (letI := Spec.Profile.standard.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 10)⁻¹ := rfl
    have henc : (letI := Spec.Profile.standard.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.standard.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

/-- The automated profile signs a message of the adversary's choice within 365,904 calls of `π`. -/
theorem specScheme_signsWithin_automated :
    SignsWithin (Spec.scheme .automated) (maxSignings := 33_981_680) (calls := 365_904)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) := by
  obtain ⟨z, Mg, Mc, hz, hzt, hg, hg1, hc, hc1, hmain⟩ := certificateN_automated
  have h := Spec.signsWithin_of_certificateN .automated 288_097 hz hzt ?_ hg1 ?_ hc1 ?_
    (by decide +kernel)
  · rw [show Spec.signFixed + 288_097 = 365_904 from by decide] at h
    exact Transfer.signsWithin_of_onPaths _ h
  all_goals
    have hland : (letI := Spec.Profile.automated.params; landFail) = 1 - ((2 : ℝ≥0∞) ^ 0)⁻¹ := rfl
    have henc : (letI := Spec.Profile.automated.params; encodeFail) = rejectShare := by
      simp [encodeFail, rejectShare, codeWords]
  · rwa [hland]
  · rwa [henc]
  · have hd : (letI := Spec.Profile.automated.params; digestCalls * digestCallCost) = 1 := by decide
    unfold freshBound
    rw [hland, henc, hd]
    exact hmain

end leanSphincs.Signing

end
