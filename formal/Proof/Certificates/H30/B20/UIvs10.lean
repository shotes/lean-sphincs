module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs10

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b20_50_ok : intervals_h30_b20_50.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_51_ok : intervals_h30_b20_51.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_52_ok : intervals_h30_b20_52.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_53_ok : intervals_h30_b20_53.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_54_ok : intervals_h30_b20_54.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
