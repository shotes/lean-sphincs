module

public import Proof.Quantum.Choice.Public
public import Proof.Quantum.Games.Instances
public import Proof.Quantum.Parallel.DirectToChoice
public import Proof.Quantum.Parallel.Double
public import Proof.Quantum.Compat.Security

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

theorem rpmWin_eq (p : Profile) (a : Adversary P Rpm) :
    rpmWin p a = permutationWin keccakStateEquiv p a := by
  rw [rpmWin, sampledWin, sampledWin_uniform, avg_prod]
  rfl

theorem rpmSecure_widen (p : Profile) {b : ℕ → ℝ≥0∞}
    (h : Secure (2 * P) Rpm (uniform PermWorld) (permutations (2 * P)) (permHonest p) p.limit b) :
    Secure P RpmC (uniform PermWorld) (choicePermutations P) (permHonest p) p.limit b :=
  secure_widen (QuantumGame.Choice.rpmSplit (X × Z)) (QuantumGame.Choice.rpmDummies 0)
    (A := fun w : PermWorld => rpmAction w.1)
    (fun w => QuantumGame.Choice.rpmDummies_fixed 0 (keccakStateEquiv.symm.trans
      (w.1.trans keccakStateEquiv))) h

end leanSphincs.QuantumGame.Parallel
