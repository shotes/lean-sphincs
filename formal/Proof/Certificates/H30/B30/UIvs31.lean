module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataAux
public import Proof.Certificates.H30.B30.UDataIvs31

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b30_155_ok : intervals_h30_b30_155.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_156_ok : intervals_h30_b30_156.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_157_ok : intervals_h30_b30_157.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_158_ok : intervals_h30_b30_158.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_159_ok : intervals_h30_b30_159.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel

end leanSphincs.Security.Unified
