module

public import Proof.Qrpm.Support
public import Proof.Qrpm.Swap

@[expose] public section

/-! The support bounds for the concrete `force`. -/

namespace leanSphincs.QuantumGame.Qrpm

open Model Spec Private
open scoped ENNReal

theorem force_confined {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]
    [Nonempty S] : Confined (force (J := J) (S := S)) :=
  ⟨force_forward, force_inverse⟩

theorem shake_support (p : Profile) (r : Edge → Rate) (π : Equiv.Perm KeccakState)
    (t : BasisQuery) :
    avg (fun θ : Seed × (Edge → Cap) ↦ flag (basisAnswer π t ≠
      basisAnswer (force (shakeSource p θ.1 (fillRate r θ.2)) (fillRate r θ.2) π) t)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ + 2 * (Fintype.card Edge : ℝ≥0∞) * (2 ^ 512 : ℝ≥0∞)⁻¹ :=
  shake_support_of force_confined p r π t

theorem prf_support (P : Word) (r : Bases) (π : Equiv.Perm KeccakState) (t : BasisQuery) :
    avg (fun θ : Seed × (Req → Tail) ↦ flag (basisAnswer π t ≠
      basisAnswer (force (prfSource P θ.1 (fillHead r θ.2)) (fillHead r θ.2) π) t)) ≤
      (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 320 : ℝ≥0∞) * (2 ^ 1440 : ℝ≥0∞)⁻¹ :=
  prf_support_of force_confined P r π t

end leanSphincs.QuantumGame.Qrpm
