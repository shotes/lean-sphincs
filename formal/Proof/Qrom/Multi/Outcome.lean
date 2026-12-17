module

public import Proof.Quantum.Multi.Budgets

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Shared

variable {n : ℕ}

/-- The verifier returns a bit for the selected user's exact forgery bytes. -/
def Won : Set (Multi.Output n × Bool) :=
  {o | o.2 = true ∧ (o.1.1.1, o.1.1.2.1, some o.1.1.2.2) ∉ o.1.2}

theorem mem_Won (o : Multi.Output n) (v : Bool) :
    (o,v) ∈ Won ↔ v = true ∧ QuantumGame.fresh (o.1.2, localLog o.1.1 o.2) := by
  simp only [Won, Set.mem_ofPred_eq, QuantumGame.fresh, mem_localLog]

theorem verified_mem_Won (h : Multi.Honest n) (o : Multi.Output n) :
    (o, (h o.1.1).verify o.1.2) ∈ Won ↔ Multi.wins h o := Iff.rfl

end leanSphincs.QuantumGame.Multi.Shared
