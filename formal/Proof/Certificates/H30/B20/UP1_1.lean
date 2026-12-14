module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataNear

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h30_b20_1_c0 : checkProbCells 160 30 20 17 10 0 envExc_h30_b20 (p1Tabs_h30_b20_1.getD 0 ⟨0, []⟩) 0 15 = true := by decide +kernel
theorem p1Tabs_h30_b20_1_c1 : checkProbCells 160 30 20 17 10 0 envExc_h30_b20 (p1Tabs_h30_b20_1.getD 0 ⟨0, []⟩) 15 15 = true := by decide +kernel
theorem p1Tabs_h30_b20_1_c2 : checkProbCells 160 30 20 17 10 0 envExc_h30_b20 (p1Tabs_h30_b20_1.getD 0 ⟨0, []⟩) 30 16 = true := by decide +kernel
theorem p1Tabs_h30_b20_1_ok : p1Tabs_h30_b20_1.all (checkProbTable 160 30 20 17 10 0 envExc_h30_b20) = true :=
  probTables_one_of_cells 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkProbCells_append (checkProbCells_append p1Tabs_h30_b20_1_c0 p1Tabs_h30_b20_1_c1) p1Tabs_h30_b20_1_c2)

end leanSphincs.Security.Unified
