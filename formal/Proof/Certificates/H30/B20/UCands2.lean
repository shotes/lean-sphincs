module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataCands0

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h30_b20_2_ok : deltaCands_h30_b20_2.all (checkDeltaCand 160 30 20 17 10 envDelta_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
