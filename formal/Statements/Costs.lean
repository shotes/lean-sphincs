module

public import Proof.Signing.Spec
public import Proof.Spec.Costs

@[expose] public section

/-!
# leanSPHINCS: the costs of the honest parties

Key generation and verification make a fixed number of calls of `π` (`fixedCosts…`). Signing is
bounded for a message chosen by an adversary that sees the public key, makes its own calls of `π`
and `π⁻¹` and asks for earlier signatures, except with a probability linear in those calls
(`signingCost…`).
-/

namespace leanSphincs

open Model
open scoped ENNReal

/-- The standard profile: key generation makes at most 628,748 calls of `π` and a verification at
most 920. -/
theorem fixedCostsStandardUsers : CostsAtMost (Spec.scheme .standard) 628_748 920 :=
  Spec.costsAtMost .standard

/-- The automated profile: key generation makes at most 643,825,664 calls of `π` and a verification
at most 920. -/
theorem fixedCostsAutomatedUsers : CostsAtMost (Spec.scheme .automated) 643_825_664 920 :=
  Spec.costsAtMost .automated

/-- The standard profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 130,687 signing requests, the signer returns a signature within 355,857 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostStandardUsers :
    SignsWithin (Spec.scheme .standard) (maxSignings := 130_687) (calls := 355_857)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_standard

/-- The automated profile: for a message an adversary chooses after at most `q` calls of `π` and
`π⁻¹` and at most 33,981,680 signing requests, the signer returns a signature within 365,904 calls of `π`,
except with probability `(q + 1) · 2^-160`. -/
theorem signingCostAutomatedUsers :
    SignsWithin (Spec.scheme .automated) (maxSignings := 33_981_680) (calls := 365_904)
      (failure := fun q ↦ ((q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ 160) :=
  Signing.specScheme_signsWithin_automated

end leanSphincs
