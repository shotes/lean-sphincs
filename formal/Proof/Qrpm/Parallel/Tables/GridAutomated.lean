module

public import Proof.Qrpm.Parallel.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

/-- All 42 direct and 42 coherent cells of the automated profile, checked row by row. -/
theorem grid_valid_automated (m : Mode) (i : Fin 6) : ∀ j : Fin 7, gridTest .automated m i j = true := by
  cases m <;> revert i <;> decide +kernel

/-- The supplemental row of the automated profile at depth `depth72`, both modes. -/
theorem grid72_valid_automated (m : Mode) : ∀ j : Fin 7, gridTest72 .automated m j = true := by
  cases m <;> decide +kernel

end leanSphincs.QuantumGame.Parallel.Qrpm
