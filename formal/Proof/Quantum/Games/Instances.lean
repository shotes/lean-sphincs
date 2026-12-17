module

public import Proof.Quantum.Games.Public
public import Proof.Quantum.Games.Average

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.Qrom Model QuantumBridge Spec
open scoped ENNReal

section Generic

variable {I Ω : Type} {R : I → QReg} [Fintype Ω] [Nonempty Ω]

theorem sampledWin_uniform (O : Ω → QuantumRuntime (directSpec R)) (h : Ω → Honest)
    (a : Adversary R) :
    sampledWin (uniform Ω) O h a = avg fun ω ↦ winOf (O ω) (h ω) a := by
  rw [sampledWin, tsum_fintype, avg, Finset.mul_sum]
  rfl

theorem sampledWin_unitary (act : Ω → Action R) (h : Ω → Honest) (a : Adversary R) :
    sampledWin (uniform Ω) (fun ω ↦ unitaryOracle (act ω)) h a =
      avg fun ω ↦ win (act ω) (h ω) a := sampledWin_uniform _ _ _

end Generic

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sampledWin_qrpm (p : Profile) (a : Adversary (rpmReg (X × Z))) :
    sampledWin (uniform PermWorld) quantumPermutation (permHonest p) a =
      permutationWin keccakStateEquiv p a := by
  rw [sampledWin_uniform, avg_prod, permutationWin_eq]
  rfl

theorem sampledWin_qrom (enc : Bytes → D) (p : Profile) (a : Adversary (romReg D)) :
    sampledWin (uniform (HashWorld D)) quantumHashes (hashHonest enc p) a = romAt enc p a := by
  rw [sampledWin_uniform, avg_prod]
  exact avg_congr fun H ↦ avg_prod (fun t ↦ winOf (quantumHashes (D := D) (H,t))
    (hashHonest enc p (H,t)) a)

end leanSphincs.QuantumGame
