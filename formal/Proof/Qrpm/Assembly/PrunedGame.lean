module

public import Proof.Qrpm.Assembly.PrunedBound
public import Proof.Qrpm.Assembly.CutLoad
public import Proof.Quantum.Curves.Budget

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge MeasureTheory
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M)

noncomputable def compressedWin (b : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦ avg (compressed π p w.1 w.2 y f us uv m₀ b)

noncomputable def prunedWin (b : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  avg fun w : Word × Table ↦ avg fun π ↦ avg fun y ↦ avg fun f ↦ prunedAt π p w.1 w.2 y f us uv m₀ b

noncomputable def scanAmp (q : ℕ) : ℝ≥0∞ :=
  p.limit * Grades.priorRate (108*q + 2^53) (limit p) ^ (2⁻¹ : ℝ)

theorem scanAmp_le (q : ℕ) : scanAmp p q ≤ (Curves.Qrpm.budget p q).scan := by
  change scanAmp p q ≤ Grades.priorBudget p.limit (108*q + 2^53) (limit p)
  unfold scanAmp Grades.priorBudget
  exact mul_le_mul_right (Compare.root_mono (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4))) _

theorem combine {ι : Type} [Fintype ι] [Nonempty ι] (f g bad : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ i, f i ≤ (g i ^ (2⁻¹ : ℝ) + c)^2 + bad i) :
    avg f ≤ (avg g ^ (2⁻¹ : ℝ) + c)^2 + avg bad := by
  refine (avg_mono h).trans ?_
  rw [avg_add]
  refine add_le_add ?_ le_rfl
  have h' := Costs.uavg_sq_add_le g (fun _ ↦ c^2)
  change avg (fun i ↦ (g i ^ (2⁻¹ : ℝ) + (c^2) ^ (2⁻¹ : ℝ))^2) ≤
    (avg g ^ (2⁻¹ : ℝ) + (avg fun _ : ι ↦ c^2) ^ (2⁻¹ : ℝ))^2 at h'
  rwa [avg_const, Grades.rpow_inv_two_sq] at h'

/-- The root is determined by the sampled rounds. The exceptional probability is
charged outside the squared amplitude, without conditioning the permutation. -/
theorem compressed_bound {b : Adversary Ports} {q : ℕ} (hb : Bounded b q p.limit) :
    compressedWin p us uv m₀ b ≤
      (prunedWin p us uv m₀ b ^ (2⁻¹ : ℝ) + scanAmp p q)^2 + ((2 : ℝ≥0∞)^92)⁻¹ := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let bad := fun (w : Word × Table) π y f ↦ flag (¬Good π p w.1 w.2 y f)
  let err := fun w ↦ avg fun π ↦ avg fun y ↦ avg (bad w π y)
  refine le_trans ?_ (add_le_add le_rfl (avg_le (f := err) (fun w ↦ bad_le p w.1 w.2)))
  refine combine _ _ err _ fun w ↦ ?_
  refine combine _ _ (fun π ↦ avg fun y ↦ avg (bad w π y)) _ fun π ↦ ?_
  refine combine _ _ (fun y ↦ avg (bad w π y)) _ fun y ↦ ?_
  refine combine _ _ (bad w π y) _ fun f ↦ ?_
  by_cases h : Good π p w.1 w.2 y f
  · exact (Curves.le_sq_of_root_le (pruned_at_bound π p w.1 w.2 y f us uv m₀
      (root_length p y) h.1 h.2.1 h.2.2 hb)).trans le_self_add
  · have he : bad w π y f = 1 := flag_true h
    rw [he]
    refine le_trans (avg_le (c := 1) fun R ↦ ?_) le_add_self
    exact (measure_mono (Set.subset_univ Won)).trans (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
