module

public import Proof.Qrpm.Parallel.Tables.Certificate
public import Proof.Quantum.Bounds.QrpmTables

@[expose] public section

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

/-- Cell check by explicit natural cross-products at the common scale `2^560`. -/
def gridTest (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) : Bool :=
  let t := entries p m i j
  t == (1,0) || decide (ampHigh p (slots m (width j)) (depth i) ^ 2 * 2^t.2 ≤ t.1 * 2^(2*280))

/-- Both sides of the half boundary between neighbouring widths. -/
def boundaryTest (p : Profile) (m : Mode) (i : Fin 6) : Bool :=
  decide (ampHigh p (slots m (lastWidth p m i)) (depth i) ^ 2 * 2 ≤ 2^(2*280) ∧
    2^(2*280) < ampLow p (slots m (lastWidth p m i + 1)) (depth i) ^ 2 * 2)

/-- Cell check of the supplemental row at depth `depth72`. -/
def gridTest72 (p : Profile) (m : Mode) (j : Fin 7) : Bool :=
  let t := entries72 p m j
  t == (1,0) || decide (ampHigh p (slots m (width j)) depth72 ^ 2 * 2^t.2 ≤ t.1 * 2^(2*280))

/-- Both sides of the half boundary at depth `depth72`. -/
def boundaryTest72 (p : Profile) (m : Mode) : Bool :=
  decide (ampHigh p (slots m (lastWidth72 p m)) depth72 ^ 2 * 2 ≤ 2^(2*280) ∧
    2^(2*280) < ampLow p (slots m (lastWidth72 p m + 1)) depth72 ^ 2 * 2)

end leanSphincs.QuantumGame.Parallel.Qrpm
