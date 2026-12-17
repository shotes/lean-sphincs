module

public import Proof.Quantum.Compat.MultiSufCma
public import Proof.Quantum.Compat.Security

/-!
# A common permutation and independent key seeds

This file belongs to the proof-internal reformulation of `Model/Quantum/SufCma.lean`.
`ModelBridge` proves equivalence for the coherent permutation experiment. These definitions
are not part of the security model.
-/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {n P : ℕ}

abbrev PermWorld (n : ℕ) := World n (Equiv.Perm KeccakState)

/-- Every user runs `Spec.scheme p` at its own seed with the shared permutation. -/
noncomputable def permHonest (p : Profile) (w : PermWorld n) : Honest n :=
  fun i ↦ QuantumGame.permHonest p (w.1, w.2 i)

noncomputable def permutations (P : ℕ) (w : PermWorld n) :=
  Parallel.oracle P (rpmAction w.1)

noncomputable def choicePermutations (P : ℕ) (w : PermWorld n) :=
  Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z)) (rpmAction w.1))

noncomputable def rpmWinWithin (p : Profile) (q B s : ℕ)
    (a : Adversary n P Parallel.Rpm) : ℝ≥0∞ :=
  sampledWinWithin (uniform (PermWorld n)) (permutations P) (permHonest p) q B s a

noncomputable def rpmChoiceWinWithin (p : Profile) (q B s : ℕ)
    (a : Adversary n P Parallel.CoherentPermutationPorts) : ℝ≥0∞ :=
  sampledWinWithin (uniform (PermWorld n)) (choicePermutations P) (permHonest p) q B s a

/-- At most `q` rounds of `P` classically directed slots, `B` signing requests overall and
`limit` requests to the forged user on the winning run. -/
def QrpmDirectSecure (p : Profile) (n P q B limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Adversary n P Parallel.Rpm, rpmWinWithin p q B limit a ≤ bound

/-- As `QrpmDirectSecure`, with a coherent direction in each of the `P` slots. -/
def QrpmCoherentSecure (p : Profile) (n P q B limit : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ a : Adversary n P Parallel.CoherentPermutationPorts,
    rpmChoiceWinWithin p q B limit a ≤ bound

end leanSphincs.QuantumGame.Multi
