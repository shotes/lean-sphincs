module

public import Proof.Certificates.H30.B30.UDataEnv
public import Proof.Certificates.H30.B30.UDataExc16

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b30_64_c0 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_64.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem excTabs_h30_b30_64_c1 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_64.getD 0 ⟨0, []⟩) 20 20 = true := by decide +kernel
theorem excTabs_h30_b30_64_c2 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_64.getD 0 ⟨0, []⟩) 40 20 = true := by decide +kernel
theorem excTabs_h30_b30_64_c3 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_64.getD 0 ⟨0, []⟩) 60 20 = true := by decide +kernel
theorem excTabs_h30_b30_64_c4 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_64.getD 0 ⟨0, []⟩) 80 20 = true := by decide +kernel
theorem excTabs_h30_b30_64_ok : excTabs_h30_b30_64.all (checkHingeTable 160 30 30 17 10 0 false envExc_h30_b30) = true :=
  hingeTables_one_of_cells 100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append excTabs_h30_b30_64_c0 excTabs_h30_b30_64_c1) excTabs_h30_b30_64_c2) excTabs_h30_b30_64_c3) excTabs_h30_b30_64_c4)

end leanSphincs.Security.Unified
