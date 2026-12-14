module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataAux
public import Proof.Certificates.H30.B20.UDataIvs30

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b20_150_ok : intervals_h30_b20_150.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_151_ok : intervals_h30_b20_151.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_152_ok : intervals_h30_b20_152.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_153_ok : intervals_h30_b20_153.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_154_ok : intervals_h30_b20_154.all (checkIntervalFast 160 40 30 20 17 10 130687 envExc_h30_b20 envDelta_h30_b20 exactN6_h30_b20 fastAux_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
