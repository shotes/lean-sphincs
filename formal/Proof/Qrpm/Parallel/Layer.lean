module

public import Proof.Qrpm.Parallel.Backward
public import Proof.Qrpm.Parallel.Flow
public import Proof.Qrpm.Parallel.Reserve
public import Proof.Qrpm.Parallel.Vector

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open IPFunctor StaticWave Stopped _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime QuantumGame.Qrpm Spec Private QuantumBridge Paths Core
  GraphRuntime.Staged GraphRuntime.Staged.Pruning
open scoped ENNReal Classical

variable {N n : ℕ} {A J : QReg} {M : Type} [Fintype M] [DecidableEq M]

noncomputable def increment (N : ℕ) : ℝ≥0∞ := 6 * (N : ℝ≥0∞) ^ (2⁻¹ : ℝ)

private theorem reserve_six (N : ℕ) (r w u : ℝ≥0∞) :
    Cut.reserve u (N * r * w) w ((6 : ℕ) : ℝ≥0∞) 0 =
      u ^ (2⁻¹ : ℝ) + increment N * (r*w) ^ (2⁻¹ : ℝ) := by
  rw [Cut.reserve, zero_mul, add_zero, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← mul_assoc, Nat.cast_ofNat]
  rfl

/-- One physical grade bound is sufficient for every intermediate call. The account is
forecast after the six-call calculation, without choosing a different future per slot. -/
theorem scheduled_bank (p : Profile) (m₀ : M) {C : ℕ}
    (B : Multiset (@Security.ForsPrice.View p.params) → Set (Store p M))
    (hb : letI := p.params; ∀ d, BareRule N C (B d) (Book.price6 d))
    (d : Multiset (@Security.ForsPrice.View p.params)) (s : ℕ)
    (σ : SubState (J × Store p M)) (ρ : SubState (A × Store p M))
    (x : QComp (Round.mixSpec X Z (@Joint.Coord p.params) M N) A J Unit)
    {disabled : (Round.mixSpec X Z (@Joint.Coord p.params) M N).Port → ℕ}
    (hd : ∀ i, disabled (.inl i) ≠ 0)
    (h0 : IFreeM.IsChargeBound x (portCharge disabled) 0)
    (h6 : IFreeM.IsChargeBound x (portCharge fun _ ↦ 1) 6)
    (he : σ = ((Round.mixR X Z N (∅, m₀)).run₂ .instruments x).post ρ ())
    (hn : n + 6*N ≤ C)
    (hg : QuerySupportedOn (fun a ↦ dbGrade a.2.1) (Set.Iic n) ρ.matrix) :
    letI := p.params
    Cut.predicted B d s σ ^ (2⁻¹ : ℝ) ≤ Cut.predicted B d s ρ ^ (2⁻¹ : ℝ) +
      increment N * (Cut.forecast Book.price6 d s * Cut.wt ρ) ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  subst σ
  apply Book.predicted_macro p B Book.price6
  intro v
  exact (block_bound (Round.mixR X Z N (∅, m₀)) (hwProjector (B v)) (fun a ↦ dbGrade a.1)
    disabled N C (N * Book.price6 v) (BareRule.frame _ (hb v) hd) x ρ h0 h6 hn hg).trans_eq
      (reserve_six N _ _ _)

end leanSphincs.QuantumGame.Parallel.Qrpm
