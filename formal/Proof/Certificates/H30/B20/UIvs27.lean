module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs27

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b20_135_ok : intervals_h30_b20_135.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_136_ok : intervals_h30_b20_136.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_137_ok : intervals_h30_b20_137.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_138_ok : intervals_h30_b20_138.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_139_ok : intervals_h30_b20_139.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
