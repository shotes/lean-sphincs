module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataNear

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h30_b30_1_c0 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_1.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_1_c1 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_1.getD 0 ⟨0, []⟩) 20 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_1_c2 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_1.getD 0 ⟨0, []⟩) 40 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_1_c3 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_1.getD 0 ⟨0, []⟩) 60 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_1_c4 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_1.getD 0 ⟨0, []⟩) 80 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_1_ok : p1Tabs_h30_b30_1.all (checkProbTable 160 30 30 17 10 0 envExc_h30_b30) = true :=
  probTables_one_of_cells 100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append p1Tabs_h30_b30_1_c0 p1Tabs_h30_b30_1_c1) p1Tabs_h30_b30_1_c2) p1Tabs_h30_b30_1_c3) p1Tabs_h30_b30_1_c4)

end leanSphincs.Security.Unified
