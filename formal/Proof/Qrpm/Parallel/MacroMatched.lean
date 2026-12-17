module

public import Proof.Qrpm.Parallel.Macro
public import Proof.Qrpm.Parallel.MacroObserve

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open Matrix _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Round Schedule StaticWave
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler simBlock)
open scoped ENNReal ComplexOrder Kronecker

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {P : ℕ} {A : QReg}

/-- Both realizations observe the same integer count on the same decompressed joint input.
The scalar counts may depend on the database; it is the *port* tests, not those counts,
that commute with decompression. -/
theorem matched (m₀ : Finset S × M) (π : Equiv.Perm (X × Z)) (d : Fin P → Bool)
    (E : QReg) (ℓ : A ≃ reg P (rpmReg (X × Z)) d × E) (sgn : Req → Resp)
    (Hh : Set Z) (Hk Hk' : Set X)
    (m : ∀ i, spongeIn X Z i × HwReg X Z (Finset S × M) → ℕ)
    (hm : ∀ i, m i = (directSet S M Hh Hk Hk' (.direct i)).indicator 1)
    (n : ∀ b, rpmReg (X × Z) b × HwReg X Z (Finset S × M) → ℕ)
    (G : ∀ b, HwReg X Z (Finset S × M) → Equiv.Perm (rpmReg (X × Z) b))
    (hs : ∀ i, DRuns (conjReg (Cut.directOf id (runtimeR (X := X) (Z := Z) m₀))
      (compressReg X Z (Finset S × M)) compressReg_mul_self conjTranspose_compressReg)
        m (simBlock π i) (fun a ↦ (G i a.2 a.1, a.2)) (n i))
    (hl : DRuns (conjReg (mixR X Z P m₀) (compressReg X Z (Finset S × M))
      compressReg_mul_self conjTranspose_compressReg) (mixCnt S M Hh Hk Hk' P)
        (layerCore S M π d) (fun a ↦ (act P (fun b ↦ G b a.2) d a.1, a.2))
        (fun a ↦ ∑ j, n (d j) (a.1 j, a.2)))
    (ρ : St X Z S M A) (hρ : ρ.PosSemidef) :
    (mixR X Z P m₀).totalWeight .instruments (mixLaneMass S M P Hh Hk Hk')
        (layerBlock S M π d E ℓ) ρ =
      (runtimeOf (Cut.directOf id (runtimeR m₀)) sgn).totalWeight .instruments
        (directWeight (runtimeR m₀) (spongeMass Hh Hk Hk'))
          ((simCompiler π).translate (callMacro d E ℓ)) ρ := by
  let C := compressReg X Z (Finset S × M)
  let O := Cut.directOf id (runtimeR (X := X) (Z := Z) m₀)
  let w := directWeight (runtimeR m₀) (spongeMass Hh Hk Hk')
  have hw : ∀ i (σ : Matrix (spongeIn X Z i × O.D) (spongeIn X Z i × O.D) ℂ), σ.PosSemidef →
      cntMass (m i) (MatrixMap.conj ((1 : Matrix (spongeIn X Z i) (spongeIn X Z i) ℂ) ⊗ₖ C) σ) =
        w (.direct i) σ := by
    intro i σ hσ
    refine Eq.trans ?_ (directWeight_compress m₀ Hh Hk Hk' (.direct i) σ hσ)
    rw [directWeight_as_diag, hm]
    exact (diagMass_eq_cnt _ (hσ.mul_mul_conjTranspose_same _)).symm
  refine Eq.trans ?_ (compiled_cntMass (simCompiler π) O sgn w _
    (directWeight_as_diag Hh Hk Hk' m₀) C compressReg_mul_self conjTranspose_compressReg
    m hw G n hs d E ℓ hρ).symm
  have hτ := posSemidef_callInput ℓ hρ
  refine (totalWeight_frameBlock (mixR X Z P m₀) _ (layerCore S M π d) E ℓ ρ).trans ?_
  refine Eq.trans ?_ (hl.weight _ (hτ.mul_mul_conjTranspose_same _))
  refine (transportWeight_conjReg (mixR X Z P m₀) C compressReg_mul_self conjTranspose_compressReg
    (mixLaneMass S M P Hh Hk Hk') (fun i ↦ cntMass (mixCnt S M Hh Hk Hk' P i)) ?_
    (layerCore S M π d) hτ).symm
  intro i σ hσ
  exact (mixLaneMass_eq_cnt S M Hh Hk Hk' P i _ (hσ.mul_mul_conjTranspose_same _)).symm.trans
    (mixLaneMass_compress (S := S) (M := M) P Hh Hk Hk' i σ hσ)

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
