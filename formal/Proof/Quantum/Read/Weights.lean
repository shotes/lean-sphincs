module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Mixed
public import VCVio.Quantum.Comp.QueryMass

@[expose] public section

open Matrix IPFunctor
open scoped ENNReal ComplexOrder

universe u v w u₁ v₁

namespace Quantum.Sponge

open Quantum QuantumRuntime

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {L : LocalSig.{u, v}}
  (I : L.Interp) {Ω : QReg → Type w} {A : QReg}

/-- Total weights are homogeneous in the weight. -/
theorem totalWeight_const_mul_weight (c : ℝ≥0∞)
    (w : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (x : QuantumComp L spec Ω A) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight I (fun i σ ↦ c * w i σ) x ρ = c * R.totalWeight I w x ρ := by
  show ∑' j, _ = c * ∑' j, _
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun j ↦ R.queryWeight_const_mul I c x ρ j

/-- **Charged traces.** With a charge `κ` and at most `n` charge on every path, the traces of the
inputs of the calls, each weighted by the charge of its port, add up to at most `n` times the
initial trace. -/
theorem totalWeight_chargeTrace_le (κ : spec.Port → ℕ) (x : QuantumComp L spec Ω A) :
    ∀ {n : ℕ}, IFreeM.IsChargeBound x (portCharge κ) n →
      ∀ {ρ : Matrix (A × R.D) (A × R.D) ℂ}, ρ.PosSemidef →
        R.totalWeight I (fun i σ ↦ κ i * ENNReal.ofReal σ.trace.re) x ρ ≤
          n * ENNReal.ofReal ρ.trace.re := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ =>
    intro n _ ρ _
    simp
  | primBind _ o k ih =>
    intro n hx ρ hρ
    rw [isChargeBound_portCharge_primBind_iff] at hx
    rw [totalWeight_primBind]
    calc ∑' b, R.totalWeight I _ (k b) (((I o).frame R.D).branch b ρ)
        ≤ ∑' b, (n : ℝ≥0∞) * ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re :=
          tsum_le_tsum fun b ↦
            ih b (hx b) (((I o).frame R.D).posSemidef_branch_apply b hρ)
      _ = n * ∑' b, ENNReal.ofReal (((I o).frame R.D).branch b ρ).trace.re :=
          ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
          ((((I o).frame R.D).isCPTNIFamily).tsum_ofReal_trace_re_le hρ) zero_le
  | queryBind _ i E ℓ k ih =>
    intro n hx ρ hρ
    rw [isChargeBound_portCharge_queryBind_iff] at hx
    rw [totalWeight_queryBind, trace_callInput]
    have hs : ∑' r, R.totalWeight I (fun i σ ↦ κ i * ENNReal.ofReal σ.trace.re) (k r)
        ((R.queryStep i E ℓ).branch r ρ) ≤ ((n - κ i : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re :=
      (tsum_le_tsum fun r ↦ ih r (hx.2 r)
        ((R.queryStep i E ℓ).posSemidef_branch_apply r hρ)).trans
        (ENNReal.tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left
          ((R.queryStep i E ℓ).isCPTNIFamily.tsum_ofReal_trace_re_le hρ) zero_le))
    calc _ ≤ κ i * ENNReal.ofReal ρ.trace.re +
          ((n - κ i : ℕ) : ℝ≥0∞) * ENNReal.ofReal ρ.trace.re := add_le_add le_rfl hs
      _ = n * ENNReal.ofReal ρ.trace.re := by
          rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hx.1]

end Quantum.Sponge

end
