module

public import Proof.Qrpm.Multi.Instances
public import Proof.Quantum.Multi.OneLaw

/-! # Erasing the unique user index preserves the coherent winning mass -/

@[expose] public section

namespace leanSphincs.QuantumGame.Multi

open _root_.Quantum QuantumBridge Model Spec
open scoped ENNReal

variable {P : ℕ}

def OneUser.permWorld : QuantumGame.PermWorld ≃ PermWorld 1 where
  toFun w := (w.1, fun _ ↦ w.2)
  invFun w := (w.1, w.2 0)
  left_inv _ := rfl
  right_inv w := Prod.ext rfl (funext fun i ↦ congrArg w.2 (Subsingleton.elim 0 i))

theorem OneUser.permHonest_permWorld (p : Profile) (w : QuantumGame.PermWorld) :
    permHonest p (OneUser.permWorld w) = fun _ ↦ QuantumGame.permHonest p w :=
  funext fun _ ↦ rfl

section
variable {I : Type} {R : I → QReg} (p : Profile)
  (O : Equiv.Perm KeccakState → QuantumRuntime (directSpec (Parallel.reg P R)))

theorem OneUser.sampledWinWithin_uniform {I Ω : Type} [Fintype Ω] [Nonempty Ω] {R : I → QReg}
    (O : Ω → QuantumRuntime (directSpec (Parallel.reg P R))) (h : Ω → QuantumGame.Honest)
    (q s : ℕ) (a : Parallel.Adversary P R) :
    Parallel.sampledWinWithin (uniform Ω) O h q s a =
      avg fun w ↦ QuantumGame.winWithin (O w) (h w) q s a := by
  rw [Parallel.sampledWinWithin, QuantumGame.sampledWinWithin, tsum_fintype, avg,
    Finset.mul_sum]
  rfl

private theorem sampleWithin_one (q B s : ℕ) (a : Adversary 1 P R) :
    sampledWinWithin (uniform (PermWorld 1)) (fun w ↦ O w.1) (permHonest p) q B s a =
      Parallel.sampledWinWithin (uniform QuantumGame.PermWorld) (fun w ↦ O w.1)
        (QuantumGame.permHonest p) q (min B s) (toParallel a) := by
  rw [sampledWinWithin_uniform, OneUser.sampledWinWithin_uniform]
  refine (avg_equiv OneUser.permWorld _).symm.trans (avg_congr fun w ↦ ?_)
  rw [OneUser.permHonest_permWorld]
  exact (winWithin_toParallel _ _ q B s a).symm

end

theorem rpmChoiceWinWithin_one (p : Profile) (q B s : ℕ) (a : Adversary 1 P Parallel.RpmC) :
    rpmChoiceWinWithin p q B s a = Parallel.rpmChoiceWinWithin p q (min B s) (toParallel a) :=
  sampleWithin_one p (fun σ ↦ Parallel.oracle P (Choice.choiceAct (Choice.rpmSplit (X × Z))
    (rpmAction σ))) q B s a

end leanSphincs.QuantumGame.Multi
