module

public import Proof.Quantum.StaticWave.Continuation
public import Proof.Quantum.Curves.Root

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

/-- `p` is the mass already in the event; `r` is the joint mass times the
remaining stream's conditional fresh rate. The verifier can use part of the
same rate. `e` is independent of the stream. -/
noncomputable def reserve (p r w : ℝ≥0∞) (k e : ℝ≥0∞) : ℝ≥0∞ :=
  p ^ (2⁻¹ : ℝ) + k * r ^ (2⁻¹ : ℝ) + e * w ^ (2⁻¹ : ℝ)

theorem reserve_mono {p r w k e p' r' w' k' e' : ℝ≥0∞}
    (hp : p ≤ p') (hr : r ≤ r') (hw : w ≤ w') (hk : k ≤ k') (he : e ≤ e') :
    reserve p r w k e ≤ reserve p' r' w' k' e' :=
  add_le_add (add_le_add (Compare.root_mono hp) (mul_le_mul' hk (Compare.root_mono hr)))
    (mul_le_mul' he (Compare.root_mono hw))

theorem reserve_spend {p p' r w : ℝ≥0∞} (k e : ℝ≥0∞)
    (h : p' ^ (2⁻¹ : ℝ) ≤ p ^ (2⁻¹ : ℝ) + r ^ (2⁻¹ : ℝ)) :
    reserve p' r w k e ≤ reserve p r w (k+1) e := by
  unfold reserve
  rw [add_mul, one_mul, add_comm (k * _), ← add_assoc]
  exact add_le_add (add_le_add h le_rfl) le_rfl

theorem reserve_pay {p p' r w : ℝ≥0∞} (k e δ : ℝ≥0∞)
    (h : p' ^ (2⁻¹ : ℝ) ≤ p ^ (2⁻¹ : ℝ) + δ * w ^ (2⁻¹ : ℝ)) :
    reserve p' r w k e ≤ reserve p r w k (e+δ) := by
  unfold reserve
  refine (add_le_add (add_le_add h le_rfl) le_rfl).trans_eq ?_
  rw [add_mul]; ac_rfl

variable {ι : Type} {f p r w : ι → ℝ≥0∞} {k e : ℝ≥0∞}

/-- Combining branches does not require the event, rate and branch weight
to be independent. In particular, this step does not maximize over views. -/
theorem reserve_tsum (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ reserve (p i) (r i) (w i) k e) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ reserve (∑' i, p i) (∑' i, r i) (∑' i, w i) k e := by
  let t (i : ι) := (p i ^ (2⁻¹ : ℝ) + k * r i ^ (2⁻¹ : ℝ)) ^ 2
  have ht (i : ι) : t i ^ (2⁻¹ : ℝ) = p i ^ (2⁻¹ : ℝ) + k * r i ^ (2⁻¹ : ℝ) :=
    Grades.rpow_inv_two_sq _
  have h₁ := Costs.rpow_inv_two_tsum_le_mul_add (F := f) (τ := w) (t := t) e fun i ↦ by
    rw [ht, add_comm]; exact h i
  have h₂ := Costs.rpow_inv_two_tsum_le_mul_add (F := t) (τ := r) (t := p) k fun i ↦ by
    rw [ht, add_comm]
  rw [add_comm] at h₁ h₂
  exact h₁.trans (add_le_add h₂ le_rfl)

theorem reserve_avg [Fintype ι] (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ reserve (p i) (r i) (w i) k e) :
    avg f ^ (2⁻¹ : ℝ) ≤ reserve (avg p) (avg r) (avg w) k e := by
  have hs := reserve_tsum h
  simp only [tsum_fintype] at hs
  simp only [avg, reserve, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
  refine (mul_le_mul_right hs _).trans_eq ?_
  unfold reserve
  rw [mul_add, mul_add]; ac_rfl

variable {A : Type} [Fintype A] {Y : ι → Type} [∀ i, Fintype (Y i)]

theorem reserve_branches (d : DSubInstrument A ι Y) (ρ : SubState A) (ε : ℝ≥0∞)
    (h : ∀ i, f i ^ (2⁻¹ : ℝ) ≤ reserve (p i) (ε * wt (d.post ρ i)) (wt (d.post ρ i)) k e) :
    (∑' i, f i) ^ (2⁻¹ : ℝ) ≤ reserve (∑' i, p i) (ε * wt ρ) (wt ρ) k e := by
  refine (reserve_tsum (w := fun i ↦ wt (d.post ρ i)) (r := fun i ↦ ε * wt (d.post ρ i)) h).trans
    (reserve_mono le_rfl ?_ (sumPost d ρ) le_rfl le_rfl)
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (sumPost d ρ) _

/-- Commute a continuation through a bind even when the intermediate outcome
space is infinite. This is the split at the private stopped transcript. -/
theorem Weight.bind {κ J : Type} [Fintype J] (d : DSubInstrument A ι Y)
    (b : ∀ i, SubInstrument (Y i) J κ) (o : κ) {g : SubState J → ℝ≥0∞} (hg : Weight J g)
    (ρ : SubState A) :
    g ((d.bind b).post ρ o) = ∑' i, g ((b i).post (d.post ρ i) o) := by
  refine hg.distribute _ (fun i ↦ (b i).post (d.post ρ i) o) ?_ ?_
  · exact (d.isCPTNIFamily.comp_eval (fun i ↦ (b i).isCPTNIFamily) o).summable_apply ρ.matrix
  · rw [DSubInstrument.matrix_post, DSubInstrument.branch_bind_apply]
    rfl

theorem Payoff.bind_sum {κ J : Type} [Fintype J] (d : DSubInstrument A ι Y)
    (b : ∀ i, SubInstrument (Y i) J κ) (g : κ → SubState J → ℝ≥0∞) (hg : ∀ o, Payoff (g o))
    (ρ : SubState A) :
    (∑' o, g o ((d.bind b).post ρ o)) = ∑' i, ∑' o, g o ((b i).post (d.post ρ i) o) := by
  rw [tsum_comm (f := fun i o ↦ g o ((b i).post (d.post ρ i) o))]
  exact tsum_congr fun o ↦ (hg o).weight.bind d b o ρ

end leanSphincs.QuantumGame.StaticWave.Cut
