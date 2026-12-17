module

public import Proof.Qrpm.Parallel.MacroLaneWeight
public import Proof.Qrpm.Parallel.MacroMatched
public import Proof.Qrpm.Parallel.MacroVector

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Round Schedule StaticWave
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open scoped ComplexOrder

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {P : ℕ} {A : QReg}

/-- The six sublayer exposure sums are exactly the exposures of the compiled call,
including when the direction vector is mixed or inputs are repeated. -/
theorem totalWeight_layerBlock_eq (m₀ : Finset S × M) (π : Equiv.Perm (X × Z))
    (d : Fin P → Bool) (E : QReg) (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E)
    (sgn : Req → Resp) (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M A) (hρ : ρ.PosSemidef) :
    (mixR X Z P m₀).totalWeight .instruments (mixLaneMass S M P Hh Hk Hk')
        (layerBlock S M π d E ℓ) ρ =
      (runtimeOf (Cut.directOf id (runtimeR m₀)) sgn).totalWeight .instruments
        (directWeight (runtimeR m₀) (spongeMass Hh Hk Hk'))
          ((simCompiler π).translate (callMacro d E ℓ)) ρ := by
  let rd := read2 (X := X) (Z := Z) (M := Finset S × M)
  let mp := hidMp (M := Finset S × M) Hh Hk Hk'
  let C := compressReg X Z (Finset S × M)
  let R := conjReg (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)) C
    compressReg_mul_self conjTranspose_compressReg
  let Q := conjReg (mixR X Z P m₀) C compressReg_mul_self conjTranspose_compressReg
  refine matched m₀ π d E ℓ sgn Hh Hk Hk' (mOfMp mp) ?_
    (fun b a ↦ laneCnt rd π mp b (inOf b a.1).1 a.2)
    (fun b t ↦ rpmAct (phiOf rd π t) b) ?_ ?_ ρ hρ
  · intro i
    cases i <;> rfl
  · exact simBlock_cnt (R := R) rd (conjReg_runtimeR_step_h m₀) (conjReg_runtimeR_step_k m₀)
      (conjReg_runtimeR_step_k' m₀) mp π
  · exact layerCore_cnt (Q := Q) rd (conjReg_mixR_step_layer m₀) (mixCnt S M Hh Hk Hk' P) mp
      (mixCnt_layer S M Hh Hk Hk') π d

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
