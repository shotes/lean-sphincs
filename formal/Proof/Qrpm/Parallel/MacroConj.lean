module

public import Proof.Quantum.StaticWave.TotalDB

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open Matrix StaticWave _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
open scoped Kronecker ENNReal ComplexOrder

variable {ψ : QuantumOracleSpec.{0,0}} (R : QuantumRuntime ψ) (C : Matrix R.D R.D ℂ)
  (hC : C * C = 1) (hCh : Cᴴ = C)
  (w : ∀ i, Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ → ℝ≥0∞)

/-- Transport a query observable through the change of basis of the private register. -/
theorem transportWeight_conjReg
    (v : ∀ i, Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ → ℝ≥0∞)
    (hw : ∀ i (σ : Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ), σ.PosSemidef →
      v i (MatrixMap.conj ((1 : Matrix (ψ.In i) (ψ.In i) ℂ) ⊗ₖ C) σ) = w i σ)
    {A : QReg} {W : QReg → Type} (x : QuantumComp .instruments ψ W A)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    (conjReg R C hC hCh).totalWeight .instruments v x
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ) = R.totalWeight .instruments w x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure A a => rw [totalWeight_pure, totalWeight_pure]
  | primBind A o k ih =>
    rw [totalWeight_primBind, totalWeight_primBind]
    refine tsum_congr fun b ↦ ?_
    erw [Sector.frame_branch_conj .instruments o (D := R.D) C b ρ]
    exact ih b (((LocalSig.Interp.instruments o).frame R.D).posSemidef_branch_apply b hρ)
  | queryBind A i E e k ih =>
    rw [totalWeight_queryBind, totalWeight_queryBind]
    congr 1
    · have ht := callInput_amplifyLeft (MatrixMap.conj C) e ρ
      rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj] at ht
      exact (congrArg (v i) ht).trans (hw i _ (posSemidef_callInput e hρ))
    · refine tsum_congr fun b ↦ ?_
      rw [TotalDB.queryStep_conjReg]
      exact ih b ((R.queryStep i E e).posSemidef_branch_apply b hρ)

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
