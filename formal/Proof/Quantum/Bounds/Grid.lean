module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The depth and width grid of the parallel tables

Definitions only: the six MAXDEPTH rows `depth i`, the supplemental row `depth72`, the widths
`width j` and the dyadic numbers `Certificate.dyad n e = n / 2^e` in which the table entries are
written.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel

/-- MAXDEPTH rows and widths, in increasing order. -/
def depth (i : Fin 6) : ℕ := 2 ^ (![20,30,40,50,60,64] i : ℕ)

/-- The supplemental MAXDEPTH row beyond the six rows of `depth`. -/
def depth72 : ℕ := 2^72

def width (j : Fin 7) : ℕ := 2 ^ (10*j.val)

namespace Certificate

noncomputable def dyad (n e : ℕ) : ℝ≥0∞ := n / 2^e

end Certificate

end leanSphincs.QuantumGame.Parallel
