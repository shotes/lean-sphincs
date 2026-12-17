module

public import Proof.Qrpm.Parallel.Tables.Data

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

/-- All 42 direct and 42 coherent cells of the standard profile, checked row by row. -/
theorem grid_valid_standard (m : Mode) (i : Fin 6) : ∀ j : Fin 7, gridTest .standard m i j = true := by
  cases m <;> revert i <;> decide +kernel

/-- The supplemental row of the standard profile at depth `depth72`, both modes. -/
theorem grid72_valid_standard (m : Mode) : ∀ j : Fin 7, gridTest72 .standard m j = true := by
  cases m <;> decide +kernel

end leanSphincs.QuantumGame.Parallel.Qrpm
