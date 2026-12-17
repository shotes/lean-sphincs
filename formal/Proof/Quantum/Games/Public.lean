module

public import Proof.Quantum.Games.Encoding
public import Proof.Quantum.Games.Honest
public import Proof.Quantum.Sponge.KeccakBytes

@[expose] public section

namespace leanSphincs.QuantumGame

open Spec Model QuantumBridge _root_.Quantum.Qrom OracleComp
open scoped ENNReal

/-- Fixed-function evaluation for the permutation reduction. -/
def rpmHonest (p : Profile) (s : Seed) (σ : Equiv.Perm KeccakState) : Honest :=
  honest p s (hashesOf σ)

theorem schemeAt_eq (p : Profile) (s : Seed) (σ : Equiv.Perm KeccakState) :
    schemeAt p s σ = rpmHonest p s σ := by
  simp only [schemeAt, scheme, deterministic, simulateQ_keygen, simulateQ_sign,
    simulateQ_verify, evalWithAnswerFn_pure]
  rfl

theorem permutationWin_eq (p : Profile) (a : Adversary (rpmReg (X × Z))) :
    permutationWin keccakStateEquiv p a = rpmWin p a := by
  rfl

end leanSphincs.QuantumGame
