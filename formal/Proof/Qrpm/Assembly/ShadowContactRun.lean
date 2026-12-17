module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed

@[expose] public section

/-!
# Event weights with additive per-call costs

If every call (quantum or classical) of a runtime raises the potential of an event by at most a
cost `d i σ` of its input, the event weight at the end of a run is at most the initial potential
plus the summed costs of the calls, `totalWeight d` (`eventWeight_le_potential_add_totalWeight`).
No square root is taken: the bound is linear in the costs, as fits an event whose projector is
moved by each call only on the part of its input charged by `d` (direct contact with hidden rows).
-/

open IPFunctor Matrix
open scoped ENNReal ComplexOrder Kronecker

universe u v u₁ v₁ w

namespace leanSphincs.QuantumGame.Qrpm.ShadowContact

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} (Q : Matrix R.D R.D ℂ)
  (d : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)

/-- **Additive per-call costs, by induction on the program**: the summed potential of the leaves is
at most the initial potential plus the summed costs of the calls. -/
theorem tsum_potential_run_le_add_totalWeight
    (hc : ∀ i (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ), σ.PosSemidef →
      ∑' r, potential Q ((R.step i).branch r σ) ≤ potential Q σ + d i σ)
    {A : QReg} (x : QuantumComp L spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    ∑' p, potential Q ((R.run I x).branch p ρ) ≤ potential Q ρ + R.totalWeight I d x ρ := by
  classical
  induction x using QuantumComp.inductionOn with
  | pure B y =>
    rw [run_pure, tsum_eq_single (⟨_, y⟩ : Σ u, Ω u) fun p hp ↦ by
        rw [DSubInstrument.branch_ret_of_ne _ hp, LinearMap.zero_apply]
        simp [potential],
      DSubInstrument.branch_ret_self, LinearMap.id_apply]
    exact le_self_add
  | primBind B o k ih =>
    have hρb := fun b ↦ ((I o).frame R.D).posSemidef_branch_apply b hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.primBind o k)).branch p ρ) =
        ∑' b, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ)) :=
      fun p ↦ by
        rw [run_primBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q ((((I o).frame R.D).isCPTNIFamily.comp_eval
          (fun b ↦ (R.run I (k b)).isCPTNIFamily) p).summable_apply ρ)
          fun b ↦ (R.run I (k b)).posSemidef_branch_apply p (hρb b)
    simp only [hL]
    rw [tsum_comm, totalWeight_primBind]
    calc ∑' b, ∑' p, potential Q ((R.run I (k b)).branch p (((I o).frame R.D).branch b ρ))
        ≤ ∑' b, (potential Q (((I o).frame R.D).branch b ρ) +
            R.totalWeight I d (k b) (((I o).frame R.D).branch b ρ)) :=
          tsum_le_tsum fun b ↦ ih b (hρb b)
      _ = ∑' b, potential Q (((I o).frame R.D).branch b ρ) +
            ∑' b, R.totalWeight I d (k b) (((I o).frame R.D).branch b ρ) := tsum_add
      _ ≤ _ := add_le_add (tsum_potential_frame_le Q (I o) hρ) le_rfl
  | queryBind B i E ℓ k ih =>
    have hρr := fun r ↦ (R.queryStep i E ℓ).posSemidef_branch_apply r hρ
    have hL : ∀ p, potential Q ((R.run I (QuantumComp.queryBind i E ℓ k)).branch p ρ) =
        ∑' r, potential Q ((R.run I (k r)).branch p ((R.queryStep i E ℓ).branch r ρ)) :=
      fun p ↦ by
        rw [run_queryBind, DSubInstrument.branch_bind_apply]
        exact potential_tsum Q (((R.queryStep i E ℓ).isCPTNIFamily.comp_eval
          (fun r ↦ (R.run I (k r)).isCPTNIFamily) p).summable_apply ρ)
          fun r ↦ (R.run I (k r)).posSemidef_branch_apply p (hρr r)
    simp only [hL]
    rw [tsum_comm, totalWeight_queryBind]
    have hpot : ∑' r, potential Q ((R.queryStep i E ℓ).branch r ρ) =
        ∑' r, potential Q ((R.step i).branch r (callInput ℓ R.D ρ)) :=
      tsum_congr fun r ↦ potential_queryStep R Q i E ℓ r ρ
    have h1 := hc i _ (posSemidef_callInput (D := R.D) ℓ hρ)
    rw [potential_callInput, ← hpot] at h1
    calc ∑' r, ∑' p, potential Q ((R.run I (k r)).branch p ((R.queryStep i E ℓ).branch r ρ))
        ≤ ∑' r, (potential Q ((R.queryStep i E ℓ).branch r ρ) +
            R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ)) :=
          tsum_le_tsum fun r ↦ ih r (hρr r)
      _ = ∑' r, potential Q ((R.queryStep i E ℓ).branch r ρ) +
            ∑' r, R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ) := tsum_add
      _ ≤ potential Q ρ + d i (callInput ℓ R.D ρ) +
            ∑' r, R.totalWeight I d (k r) ((R.queryStep i E ℓ).branch r ρ) :=
          add_le_add h1 le_rfl
      _ = _ := add_assoc _ _ _

/-- **The event bound with additive per-call costs**: `w ≤ w ρ + ∑ d`. -/
theorem eventWeight_le_potential_add_totalWeight
    (hc : ∀ i (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ), σ.PosSemidef →
      ∑' r, potential Q ((R.step i).branch r σ) ≤ potential Q σ + d i σ)
    {A : QReg} (x : QuantumComp L spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.eventWeight I Q x ρ ≤ potential Q ρ + R.totalWeight I d x ρ := by
  rw [eventWeight_eq_tsum_potential]
  exact tsum_potential_run_le_add_totalWeight R I Q d hc x hρ

end leanSphincs.QuantumGame.Qrpm.ShadowContact

end
