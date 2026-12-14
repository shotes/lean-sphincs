module

public import Proof.Certificates.H30.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h30_b20_ok : checkPoisEnv 160 30 20 17 10 130687 envExc_h30_b20 = true := by decide +kernel
theorem envDelta_h30_b20_ok : checkPoisEnv 160 30 20 17 10 130687 envDelta_h30_b20 = true := by decide +kernel
theorem exactN6_h30_b20_ok : (match exactN6_h30_b20 with | none => true | some n6 => checkExactN6 160 30 20 17 10 130687 envExc_h30_b20.kMax n6) = true := by decide +kernel
theorem cover_h30_b20_ok : checkIntervalsCover 361721655239398469010226459513012779533283098624 1 intervals_h30_b20 = true := by decide +kernel
theorem fastAux_h30_b20_ok : checkFastAux 160 30 20 17 10 envExc_h30_b20 envDelta_h30_b20 excTabs_h30_b20 nearTabs_h30_b20 p1Tabs_h30_b20 deltaCands_h30_b20 fastAux_h30_b20 = true := by decide +kernel

end leanSphincs.Security.Unified
