import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`. It also checks that the scheme's executable
algorithms (`Spec.keygen`, `Spec.sign`, `Spec.verify`) do not depend on `Classical.choice`.
-/

/-- info: 'leanSphincs.Spec.keygen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.Spec.keygen

/-- info: 'leanSphincs.Spec.sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.Spec.sign

/-- info: 'leanSphincs.Spec.verify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.Spec.verify

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.multiUserQrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserQrpmUnforgeabilityStandard

/-- info: 'leanSphincs.multiUserQrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserQrpmUnforgeabilityAutomated

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
