module

public import Proof.Qrpm.Parallel.Schedule
public import Proof.Qrpm.Parallel.Weights

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open IPFunctor _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime Round
open scoped ENNReal

private theorem weight_zero {ψ : QuantumOracleSpec.{0,0}} (R : QuantumRuntime ψ)
    (w : ∀ i, Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ → ℝ≥0∞) (κ : ψ.Port → ℕ)
    (hw : ∀ i, κ i = 0 → ∀ σ, w i σ = 0) {A : QReg} {W : QReg → Type}
    (x : QuantumComp .instruments ψ W A) (h : IFreeM.IsChargeBound x (portCharge κ) 0)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) : R.totalWeight .instruments w x ρ = 0 := by
  induction x using QuantumComp.inductionOn with
  | pure A a => rw [totalWeight_pure]
  | primBind A o k ih =>
    rw [totalWeight_primBind]
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    exact (tsum_congr fun b ↦ ih b (h.2 (ULift.up b)) _).trans tsum_zero
  | queryBind A i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    rw [totalWeight_queryBind, hw i (Nat.eq_zero_of_le_zero h.1), zero_add]
    refine (tsum_congr fun b ↦ ih b ?_ _).trans tsum_zero
    have hb := h.2 (ULift.up b)
    rw [Nat.zero_sub] at hb
    exact hb

variable {X Z S M : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]
  [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] {P : ℕ} {A : QReg}

theorem layerBlock_read (m₀ : Finset S × M) (π : Equiv.Perm (X × Z))
    (d : Fin P → Bool) (E : QReg) (e : A ≃ reg P (rpmReg (X × Z)) d × E)
    (Hh : Set Z) (Hk Hk' : Set X) (ρ : St X Z S M A) :
    (mixR X Z P m₀).totalWeight .instruments (mixReadMass P Hh Hk Hk')
      (Schedule.layerBlock S M π d E e) ρ = 0 := by
  let κ : (mixSpec X Z S M P).Port → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  refine weight_zero (mixR X Z P m₀) (mixReadMass P Hh Hk Hk') κ ?_
    (Schedule.layerBlock S M π d E e)
    (Schedule.layerBlock_charge κ (n := 0) (fun _ ↦ le_rfl) π d E e) ρ
  rintro (i | i) h σ
  · exact (Nat.one_ne_zero h).elim
  · rfl

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
