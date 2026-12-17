module

public import Model.Quantum.SufCma
public import Proof.Quantum.Compat.MultiRpmSecurity

/-! # Relabelling a transcript without changing its order or dropping failed requests -/

@[expose] public section

namespace leanSphincs.QuantumGame.ModelBridge

variable {n : ℕ}

abbrev RawLog (n : ℕ) := Model.Quantum.SigningLog n Req Spec.Bytes
abbrev Run (n : ℕ) := Multi.Forgery n × RawLog n × ℕ

/-- Reassociate the signing entries and expose the total number of signing attempts. -/
def pack (r : Run n) : Multi.GameResult n :=
  ((r.1, r.2.1.map fun e ↦ (e.1.1, e.1.2, e.2)), r.2.2, r.2.1.length)

end leanSphincs.QuantumGame.ModelBridge
