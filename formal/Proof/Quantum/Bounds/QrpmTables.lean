module

public import Proof.Quantum.Bounds.Grid
public import Proof.Quantum.Bounds.Parallel

@[expose] public section

/-!
# The parallel QRPM table

Data only: for each port mode `m`, the certified upper bound `upper p m i j` of the parallel QRPM
curve at depth `depth i` and `slots m (width j)` slots, and the largest width `lastWidth p m i`
whose bound is at most a half, with its logical work `work p m i`. The supplemental row at depth
`depth72` is `upper72 p m j`, `lastWidth72 p m` and `work72 p m`.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Spec

/-- The largest width `P` at each depth row whose `raw` bound at `slots m P` is at most a half. -/
def lastWidth : Profile → Mode → Fin 6 → ℕ
  | .standard, .direct =>
    ![227919749962143889934972604255223, 670315598847966149006705695, 670577262004974176812,
      640480666403118, 610838854, 2386092]
  | .standard, .coherent =>
    ![113959874981071944967486302127611, 335157799423983074503352847, 335288631002487088406,
      320240333201559, 305419427, 1193046]
  | .automated, .direct =>
    ![512152355290407222425051942346896, 489042827010421564980907792, 466405968228910210517,
      444799940835595, 424194295, 1657008]
  | .automated, .coherent =>
    ![256076177645203611212525971173448, 244521413505210782490453896, 233202984114455105258,
      222399970417797, 212097147, 828504]

/-- Logical work at the half-success boundary; coherent work counts logical uses. -/
def work (p : Profile) (m : Mode) (i : Fin 6) : ℕ := lastWidth p m i * depth i

/-- The largest width at depth `depth72` whose `raw` bound at `slots m P` is at most a half. -/
def lastWidth72 : Profile → Mode → ℕ
  | .standard, .direct => 36
  | .standard, .coherent => 18
  | .automated, .direct => 25
  | .automated, .coherent => 12

def work72 (p : Profile) (m : Mode) : ℕ := lastWidth72 p m * depth72

/-- Pairs `(n,e)` denote `n / 2^e`; `(1,0)` is the trivial probability cap. -/
def entries : Profile → Mode → Fin 6 → Fin 7 → ℕ × ℕ
  | .standard, .direct =>
    ![![(513,65), (513,65), (513,65), (513,65), (526,65), (518,64), (842,58)],
      ![(513,65), (513,65), (520,65), (788,65), (604,59), (954,50), (946,40)],
      ![(520,65), (781,65), (579,59), (909,50), (902,40), (902,30), (902,20)],
      ![(579,59), (908,50), (901,40), (901,30), (901,20), (901,10), (1,0)],
      ![(901,40), (901,30), (901,20), (901,10), (1,0), (1,0), (1,0)],
      ![(901,32), (901,22), (901,12), (1,0), (1,0), (1,0), (1,0)]]
  | .standard, .coherent =>
    ![![(513,65), (513,65), (513,65), (513,65), (532,65), (653,64), (808,57)],
      ![(513,65), (513,65), (523,65), (919,65), (564,58), (952,49), (946,39)],
      ![(523,65), (909,65), (540,58), (907,49), (902,39), (902,29), (902,19)],
      ![(539,58), (906,49), (901,39), (901,29), (901,19), (1,0), (1,0)],
      ![(901,39), (901,29), (901,19), (1,0), (1,0), (1,0), (1,0)],
      ![(901,31), (901,21), (901,11), (1,0), (1,0), (1,0), (1,0)]]
  | .automated, .direct =>
    ![![(513,65), (513,65), (513,65), (513,65), (522,65), (841,65), (801,59)],
      ![(513,65), (513,65), (522,65), (841,65), (801,59), (653,49), (649,39)],
      ![(522,65), (841,65), (801,59), (653,49), (649,39), (649,29), (649,19)],
      ![(801,59), (653,49), (649,39), (649,29), (649,19), (1,0), (1,0)],
      ![(649,39), (649,29), (649,19), (1,0), (1,0), (1,0), (1,0)],
      ![(649,31), (649,21), (649,11), (1,0), (1,0), (1,0), (1,0)]]
  | .automated, .coherent =>
    ![![(513,65), (513,65), (513,65), (513,65), (525,65), (1001,65), (755,58)],
      ![(513,65), (513,65), (525,65), (1001,65), (754,58), (652,48), (649,38)],
      ![(525,65), (1001,65), (754,58), (652,48), (649,38), (649,28), (649,18)],
      ![(754,58), (652,48), (649,38), (649,28), (649,18), (1,0), (1,0)],
      ![(649,38), (649,28), (649,18), (1,0), (1,0), (1,0), (1,0)],
      ![(649,30), (649,20), (649,10), (1,0), (1,0), (1,0), (1,0)]]

/-- The supplemental row at depth `depth72`, in the format of `entries`. -/
def entries72 : Profile → Mode → Fin 7 → ℕ × ℕ
  | .standard, .direct => ![(901,16), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]
  | .standard, .coherent => ![(901,15), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]
  | .automated, .direct => ![(649,15), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]
  | .automated, .coherent => ![(649,14), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0)]

noncomputable def upper (p : Profile) (m : Mode) (i : Fin 6) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries p m i j).1 (entries p m i j).2

noncomputable def upper72 (p : Profile) (m : Mode) (j : Fin 7) : ℝ≥0∞ :=
  Certificate.dyad (entries72 p m j).1 (entries72 p m j).2

end leanSphincs.QuantumGame.Parallel.Qrpm
