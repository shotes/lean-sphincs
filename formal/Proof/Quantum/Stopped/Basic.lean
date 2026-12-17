module

public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Games.Private
public import Proof.Quantum.Bounds.Common

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open Spec

abbrev Base := BitVec 160

def window {D : Type} (addr : Base → D) (b : Base) (L : ℕ) : List D :=
  (List.range L).map fun i ↦ addr (b + BitVec.ofNat 160 i)

variable {D Y V : Type}

/-- Every visited cell is recorded, including the last rejection on exhaustion. -/
def grindR (hit : Y → Bool) (read : D → Y) : List D → List (D × Y)
  | [] => []
  | d :: ds => (d, read d) :: if hit (read d) then [] else grindR hit read ds

def accepted (hit : Y → Bool) : List (D × Y) → Option (D × Y)
  | [] => none
  | p :: ps => if hit p.2 then some p else accepted hit ps

def kept (hit : Y → Bool) (view : Y → V) (tr : List (D × Y)) : Option V :=
  (accepted hit tr).map fun p ↦ view p.2

/-- Overwrite only cells in the transcript. -/
noncomputable def program [DecidableEq D] (tr : List (D × Y)) (f : D → Y) : D → Y :=
  fun d ↦ (tr.lookup d).getD (f d)

end leanSphincs.QuantumGame.Stopped
