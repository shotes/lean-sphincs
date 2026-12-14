module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs28

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b20_140_ok : intervals_h30_b20_140.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_141_ok : intervals_h30_b20_141.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_142_ok : intervals_h30_b20_142.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_143_ok : intervals_h30_b20_143.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_144_ok : intervals_h30_b20_144.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
