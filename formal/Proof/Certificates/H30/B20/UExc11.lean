module

public import Proof.Certificates.H30.B20.UDataEnv
public import Proof.Certificates.H30.B20.UDataExc2

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b20_11_c0 : checkHingeCells 160 30 20 17 10 0 true envExc_h30_b20 (excTabs_h30_b20_11.getD 0 ⟨0, []⟩) 0 15 = true := by decide +kernel
theorem excTabs_h30_b20_11_c1 : checkHingeCells 160 30 20 17 10 0 true envExc_h30_b20 (excTabs_h30_b20_11.getD 0 ⟨0, []⟩) 15 15 = true := by decide +kernel
theorem excTabs_h30_b20_11_c2 : checkHingeCells 160 30 20 17 10 0 true envExc_h30_b20 (excTabs_h30_b20_11.getD 0 ⟨0, []⟩) 30 16 = true := by decide +kernel
theorem excTabs_h30_b20_11_ok : excTabs_h30_b20_11.all (checkHingeTable 160 30 20 17 10 0 true envExc_h30_b20) = true :=
  hingeTables_one_of_cells 46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append excTabs_h30_b20_11_c0 excTabs_h30_b20_11_c1) excTabs_h30_b20_11_c2)

end leanSphincs.Security.Unified
