module

public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Games.Direct
public import Proof.Quantum.Hybrid.Mismatch

@[expose] public section

/-! Averaged total weights of the comparison game. Over a family of oracles, the inputs of the
direct calls whose answers change, or the signing calls whose replies differ, weigh at most the
number of such calls times the averaged probability of a change at a fixed input. -/

namespace leanSphincs.QuantumGame.Compare

open _root_.Quantum _root_.Quantum.Xmss.Hybrid IPFunctor
open scoped ENNReal Kronecker ComplexOrder

variable {I : Type} {R : I → QReg}

private theorem charge_eq (cl : Port I → Bool) :
    charge (R := R) (fun i ↦ if cl i then 0 else 1) =
      Sponge.portCharge (L := .instruments) (spec := spec R) fun i ↦ if cl i then 0 else 1 := by
  funext A c
  cases c <;> rfl

/-- A weight below `c` times the traces of the inputs of the calls not in `cl`, with at most `n`
such calls, has total at most `c * n`. -/
private theorem totalWeight_le (Rt : QuantumRuntime (spec R)) {α : Type} (x : QComp (spec R) U U α)
    (cl : Port I → Bool) {n : ℕ}
    (hn : IFreeM.IsChargeBound x (charge fun i ↦ if cl i then 0 else 1) n)
    (w : ∀ i, Matrix ((spec R).In i × Rt.D) ((spec R).In i × Rt.D) ℂ → ℝ≥0∞) (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) ≤
      c * n := by
  have hρ : ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix).PosSemidef :=
    (SubState.basis _).posSemidef.kronecker Rt.init.posSemidef
  have htr : ENNReal.ofReal ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix).trace.re ≤ 1 := by
    rw [Matrix.trace_kronecker, SubState.trace_basis, one_mul]
    exact ENNReal.ofReal_le_one.2 Rt.init.trace_re_le_one
  rw [charge_eq] at hn
  calc Rt.totalWeight .instruments w x ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix)
      ≤ Rt.totalWeight .instruments
          (fun i σ ↦ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        totalWeight_le_totalWeight _ _ hw _ hρ
    _ = c * Rt.totalWeight .instruments
          (fun i σ ↦ if cl i then 0 else ENNReal.ofReal σ.trace.re) x
          ((SubState.basis (A := U) ()).matrix ⊗ₖ Rt.init.matrix) :=
        Sponge.totalWeight_const_mul_weight _ _ c _ _ _
    _ ≤ c * (n * 1) := by
        gcongr
        exact (totalWeight_trace_le_of_isChargeBound _ _ cl _ hn hρ).trans (mul_le_mul_right htr _)
    _ = c * n := by rw [mul_one]

private theorem total_le (A : Action R) (h : Honest) (a : Adversary R) (cl : Port I → Bool)
    {n : ℕ} (hn : IFreeM.IsChargeBound (a h.pk) (charge fun i ↦ if cl i then 0 else 1) n)
    (w : Weight R) (c : ℝ≥0∞)
    (hw : ∀ i σ, σ.PosSemidef → w i σ ≤ c * if cl i then 0 else ENNReal.ofReal σ.trace.re) :
    total A h a w ≤ c * n :=
  totalWeight_le (runtime A h.sign) (logged (a h.pk)) cl (charge_logSigns _ [] hn) w c hw

private theorem avg_total (A : Action R) (h : Honest) (a : Adversary R) {Θ : Type} [Fintype Θ]
    (w : Θ → Weight R) :
    avg (fun t ↦ total A h a (w t)) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ) := by
  rw [avg]
  congr 1
  exact (totalWeight_fintype_sum (runtime A h.sign) .instruments w (logged (a h.pk)) _).symm

private theorem sum_le_of_avg_le {Θ : Type} [Fintype Θ] [Nonempty Θ] {f : Θ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hf : avg f ≤ δ) : ∑ t, f t ≤ Fintype.card Θ * δ := by
  calc ∑ t, f t = Fintype.card Θ * avg f := by
        rw [avg, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := by gcongr

private theorem avg_le_of_total_le (A : Action R) (h : Honest) (a : Adversary R) {Θ : Type}
    [Fintype Θ] [Nonempty Θ] (w : Θ → Weight R) {n : ℕ} {δ : ℝ≥0∞}
    (hw : total A h a (fun i σ ↦ ∑ t, w t i σ) ≤ (Fintype.card Θ * δ) * n) :
    avg (fun t ↦ total A h a (w t)) ≤ (n : ℝ≥0∞) * δ := by
  rw [avg_total]
  calc (Fintype.card Θ : ℝ≥0∞)⁻¹ * total A h a (fun i σ ↦ ∑ t, w t i σ)
      ≤ (Fintype.card Θ : ℝ≥0∞)⁻¹ * ((Fintype.card Θ * δ) * n) := by gcongr
    _ = n * δ := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul,
          mul_comm]

theorem avg_changed {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg} (A : Action R)
    (B : Θ → Action R) (h : Honest) {a : Adversary R} {q s : ℕ} (ha : Bounded a q s)
    {δ : ℝ≥0∞} (hb : ∀ i x, avg (fun t ↦ flag (A i x ≠ B t i x)) ≤ δ) :
    avg (fun t ↦ total A h a (changed A (B t))) ≤ (q : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a cls ?_ _ _ fun i σ hσ ↦ ?_)
  · have hc : (fun i : Port I ↦ if cls i then 0 else 1) = direct :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact (ha h.pk).1
  · cases i with
    | sign m => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | direct i =>
      refine sum_diagMass_le _ _ (fun p ↦ ?_) hσ
      refine le_of_eq_of_le (Finset.sum_congr rfl fun t _ ↦ ?_) (sum_le_of_avg_le (hb i p.1))
      by_cases hp : A i p.1 = B t i p.1
      · rw [flag_false (not_not.2 hp)]
        exact Set.indicator_of_notMem (not_not.2 hp) _
      · rw [flag_true hp]
        exact Set.indicator_of_mem hp _

theorem avg_differing {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg} (A : Action R)
    (h : Honest) (g : Θ → Honest) {a : Adversary R} {q s : ℕ} (ha : Bounded a q s)
    {δ : ℝ≥0∞} (hb : ∀ m, avg (fun t ↦ flag (h.sign m ≠ (g t).sign m)) ≤ δ) :
    avg (fun t ↦ total A h a (differing R h (g t))) ≤ (s : ℝ≥0∞) * δ := by
  refine avg_le_of_total_le A h a _ (total_le A h a (fun i ↦ !cls i) ?_ _ _ fun i σ _ ↦ ?_)
  · have hc : (fun i : Port I ↦ if !cls i then 0 else 1) = signing :=
      funext fun i ↦ by cases i <;> rfl
    rw [hc]
    exact (ha h.pk).2
  · cases i with
    | direct i => exact (Finset.sum_eq_zero fun _ _ ↦ rfl).trans_le zero_le
    | sign m =>
      change ∑ t, flag (h.sign m ≠ (g t).sign m) * ENNReal.ofReal σ.trace.re ≤
        _ * ENNReal.ofReal σ.trace.re
      rw [← Finset.sum_mul]
      gcongr
      exact sum_le_of_avg_le (hb m)

end leanSphincs.QuantumGame.Compare
