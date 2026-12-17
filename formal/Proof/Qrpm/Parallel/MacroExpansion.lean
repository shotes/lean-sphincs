module

public import Proof.Qrpm.Parallel.MacroConj
public import Proof.Qrpm.Parallel.MacroSum
public import Proof.Qrpm.Parallel.MacroWeight

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder Kronecker

/-- Transport the compiled execution to a basis in which each block is a controlled
permutation. The scalar block counts then add on the *initial* joint state. -/
theorem compiled_cntMass {I J : Type} {Rs : I → QReg} {Rt : J → QReg} {k P : ℕ}
    (c : Compiler Rs Rt k) (O : QuantumRuntime (directSpec Rt)) (sgn : Req → Resp)
    (w : ∀ i, Matrix ((QuantumGame.spec Rt).In i × O.D) ((QuantumGame.spec Rt).In i × O.D) ℂ → ℝ≥0∞)
    (T : ∀ i, Set ((QuantumGame.spec Rt).In i × O.D)) (hw : w = fun i ↦ diagMass (T i))
    (C : Matrix O.D O.D ℂ) (hC : C * C = 1) (hCh : Cᴴ = C)
    (m : ∀ j, Rt j × O.D → ℕ)
    (hm : ∀ j (σ : Matrix (Rt j × O.D) (Rt j × O.D) ℂ), σ.PosSemidef →
      cntMass (m j) (MatrixMap.conj ((1 : Matrix (Rt j) (Rt j) ℂ) ⊗ₖ C) σ) = w (.direct j) σ)
    (G : ∀ i, O.D → Equiv.Perm (Rs i)) (n : ∀ i, Rs i × O.D → ℕ)
    (h : ∀ i, DRuns (conjReg O C hC hCh) m (c.blk i)
      (fun q ↦ (G i q.2 q.1, q.2)) (n i))
    (d : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P Rs d × E)
    {ρ : Matrix (A × O.D) (A × O.D) ℂ} (hρ : ρ.PosSemidef) :
    (runtimeOf O sgn).totalWeight .instruments w (c.translate (callMacro d E ℓ)) ρ =
      cntMass (fun a : reg P Rs d × O.D ↦ ∑ j, n (d j) (a.1 j, a.2))
        (MatrixMap.conj ((1 : Matrix (reg P Rs d) (reg P Rs d) ℂ) ⊗ₖ C) (callInput ℓ O.D ρ)) := by
  refine (totalWeight_translate_callMacro c O sgn w T hw d E ℓ hρ).trans ?_
  have hO : ∀ i, ((conjReg (c.oracle O) C hC hCh).step i).branch () =
      MatrixMap.conj (basisMatrix fun q : Rs i × O.D ↦ (G i q.2 q.1, q.2)) := fun i ↦
    (branch_run₂_conjReg O C hC hCh (c.blk i) ()).symm.trans (h i).runs
  have hstep : ∀ i (σ : Matrix (Rs i × O.D) (Rs i × O.D) ℂ), σ.PosSemidef →
      cntMass (n i) (MatrixMap.conj ((1 : Matrix (Rs i) (Rs i) ℂ) ⊗ₖ C) σ) =
        translatedWeight c O w (.direct i) σ := fun i σ hσ ↦
    ((h i).weight _ (hσ.mul_mul_conjTranspose_same _)).symm.trans
      (transportWeight_conjReg O C hC hCh (fun j ↦ w (.direct j))
        (cntW (conjReg O C hC hCh) m) hm (c.blk i) hσ)
  have hs := posSemidef_callInput ℓ hρ
  refine (transportWeight_conjReg (c.oracle O) C hC hCh
    (fun i ↦ translatedWeight c O w (.direct i)) (fun i ↦ cntMass (n i)) hstep
    (serialPrefix Rs d P le_rfl) hs).symm.trans ?_
  exact serialPrefix_cntMass Rs d (conjReg (c.oracle O) C hC hCh) G hO (fun i ↦ cntMass (n i)) n
    (fun _ _ _ ↦ rfl) (hs.mul_mul_conjTranspose_same _)

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
