module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataAux
public import Proof.Certificates.H30.B30.UDataIvs10

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b30_50_ok : intervals_h30_b30_50.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_51_ok : intervals_h30_b30_51.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_52_ok : intervals_h30_b30_52.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_53_ok : intervals_h30_b30_53.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_54_ok : intervals_h30_b30_54.all (checkIntervalFast 160 40 30 30 17 10 33981680 envExc_h30_b30 envDelta_h30_b30 exactN6_h30_b30 fastAux_h30_b30) = true := by decide +kernel

end leanSphincs.Security.Unified
