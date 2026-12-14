module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataNear

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h30_b30_1_c0 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c1 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 20 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c2 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 40 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c3 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 60 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c4 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 80 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_ok : nearTabs_h30_b30_1.all (checkHingeTable 160 30 30 17 10 0 false envExc_h30_b30) = true :=
  hingeTables_one_of_cells 100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append nearTabs_h30_b30_1_c0 nearTabs_h30_b30_1_c1) nearTabs_h30_b30_1_c2) nearTabs_h30_b30_1_c3) nearTabs_h30_b30_1_c4)

end leanSphincs.Security.Unified
