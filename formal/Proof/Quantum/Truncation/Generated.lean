module

public import Proof.Quantum.Truncation.Static

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.Truncation

open Seeded Concrete Rpm

section Keys

variable [Params] [ShakeTable]

/-- In the independent-table experiment, fixing SHAKE and the seed fixes the public
parameter, but not the root. -/
def fixedParameter (seed : MasterSeed) : PublicParameter :=
  keyParameter (@deriveKeys _ Id (idShake ShakeTable.fn) seed)

def generatedKey (seed : MasterSeed) (f : QueryImpl HashSpec Id) : SecretKey :=
  (@keygenFromSeed _ Id _ (idHash f) (idShake ShakeTable.fn) seed).2

theorem generated_parameter (seed : MasterSeed) (f : QueryImpl HashSpec Id) :
    (generatedKey seed f).parameter = fixedParameter seed := rfl

theorem generated_seed (seed : MasterSeed) (f : QueryImpl HashSpec Id) :
    (generatedKey seed f).seed = seed := rfl

end Keys

section Automated

attribute [local instance] automatedUsersKey

/-- The full-tree signer needs only the static WOTS estimate. -/
theorem prob_bad_automated [ShakeTable] {Ω : Type} (draw : ProbComp Ω)
    (f : Ω → QueryImpl HashSpec Id) (seed : MasterSeed) {w : ℝ≥0∞}
    (hw : Pr{let i ← draw}[¬Selection.WotsGood (f i) (fixedParameter seed) seed] ≤ w) :
    Pr{let i ← draw}[SignerBad (f i) (generatedKey seed (f i)) (scanCutoff .automated)] ≤ w := by
  refine le_trans (prEvent_mono draw _ _ ?_) hw
  intro i hbad hgood
  apply hbad.not_good (scanCutoff_le .automated)
  constructor
  · rwa [generated_parameter, generated_seed]
  · exact windowsGood_automated _ _ _

end Automated

section Standard

attribute [local instance] standardUsersKey

/-- The pruned signer pays for all randomizer windows once, at the root actually computed. -/
theorem prob_bad_standard [ShakeTable] {Ω : Type} (draw : ProbComp Ω)
    (f : Ω → QueryImpl HashSpec Id) (seed : MasterSeed) {w r : ℝ≥0∞}
    (hw : Pr{let i ← draw}[¬Selection.WotsGood (f i) (fixedParameter seed) seed] ≤ w)
    (hr : Pr{let i ← draw}[¬WindowsGood (f i) (fixedParameter seed)
      (generatedKey seed (f i)).root (scanCutoff .standard)] ≤ r) :
    Pr{let i ← draw}[SignerBad (f i) (generatedKey seed (f i)) (scanCutoff .standard)] ≤ w + r := by
  apply prob_signerBad_le draw f (fun i ↦ generatedKey seed (f i)) (scanCutoff_le .standard)
  · simpa only [generated_seed, generated_parameter] using hw
  · simpa only [generated_parameter] using hr

end Standard

end leanSphincs.Quantum.Truncation

end
