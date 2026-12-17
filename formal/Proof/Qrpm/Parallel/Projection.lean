module

public import Proof.Qrpm.Assembly.Projection
public import Proof.Qrpm.Parallel.Split

@[expose] public section

/-!
# The projection envelope with explicit cut and grouped estimates

The scalar `Projection` fixes both the window cut and the grouped hardware comparison to their
scalar constants. Here they are hypotheses at arbitrary amplitudes: `S` for the cut on good worlds
and `c` for the grouped comparison before any projection. Then
`compressed ≤ (√pruned + S)^2 + 2^-92` and `frozen ≤ (√compressed + c)^2 + 2^-68 + publicLoss`.
-/

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open leanSphincs.QuantumGame.Qrpm
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
open leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge MeasureTheory
  _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (us : Req → Mark M)
  (uv : F → GraphKey.Mark M) (m : M) (b : QuantumGame.Adversary Ports)

/-- **The window cut at amplitude `S`**: the root is determined by the sampled rounds and the
exceptional probability is charged outside the squared amplitude. -/
theorem compressed_le_cut {S : ℝ≥0∞}
    (hc : ∀ π Pw T y f, Good π p Pw T y f →
      avg (compressed π p Pw T y f us uv m b) ^ (2⁻¹ : ℝ) ≤
        prunedAt π p Pw T y f us uv m b ^ (2⁻¹ : ℝ) + S) :
    compressedWin p us uv m b ≤ (prunedWin p us uv m b ^ (2⁻¹ : ℝ) + S)^2 + ((2 : ℝ≥0∞)^92)⁻¹ := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let bad := fun (w : Word × Table) π y f ↦ flag (¬Good π p w.1 w.2 y f)
  let err := fun w ↦ avg fun π ↦ avg fun y ↦ avg (bad w π y)
  refine le_trans ?_ (add_le_add le_rfl (avg_le (f := err) (fun w ↦ bad_le p w.1 w.2)))
  refine Pruning.combine _ _ err _ fun w ↦ ?_
  refine Pruning.combine _ _ (fun π ↦ avg fun y ↦ avg (bad w π y)) _ fun π ↦ ?_
  refine Pruning.combine _ _ (fun y ↦ avg (bad w π y)) _ fun y ↦ ?_
  refine Pruning.combine _ _ (bad w π y) _ fun f ↦ ?_
  by_cases h : Good π p w.1 w.2 y f
  · exact (Curves.le_sq_of_root_le (hc π w.1 w.2 y f h)).trans le_self_add
  · have he : bad w π y f = 1 := flag_true h
    rw [he]
    refine le_trans (avg_le (c := 1) fun R ↦ ?_) le_add_self
    exact (measure_mono (Set.subset_univ Won)).trans
      (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

private theorem forget (A B : Prop) (t : ℝ≥0∞) : flag A * (flag B * t) ≤ t := by
  by_cases h : A <;> by_cases k : B <;> simp [h, k]

/-- **The grouped comparison at amplitude `c`**, before any projection. Disabled worlds pay
`2^-68`. -/
theorem monitored_le_grouped {c : ℝ≥0∞}
    (hh : ∀ Pw π R, avg (Joint.restricted π p Pw R us uv m b) ≤
      (avg (Joint.bare π p Pw R us uv m b) ^ (2⁻¹ : ℝ) + c)^2) :
    monitored p us uv m b ≤
      (compressedWin p us uv m b ^ (2⁻¹ : ℝ) + c)^2 + ((2 : ℝ≥0∞)^68)⁻¹ := by
  let _ := p.params
  let err (P : Word) π := avg fun w : Joint.World ↦ flag (¬ Joint.enabled π p P w)
  have eq : compressedWin p us uv m b = avg fun P ↦ avg fun π ↦ avg fun R ↦
      avg (Joint.bare π p P R us uv m b) := by
    unfold compressedWin
    rw [avg_prod]
    refine avg_congr fun P ↦ ?_
    rw [avg_comm]
    refine avg_congr fun π ↦ ?_
    refine (Joint.avg_world_assign (fun w ↦ avg fun R ↦ Joint.bare π p P R us uv m b w)).trans ?_
    exact avg_comm (fun w R ↦ Joint.bare π p P R us uv m b w)
  rw [eq, Joint.monitored_eq_world]
  refine le_trans ?_ (add_le_add le_rfl (avg_le (f := fun P ↦ avg (err P)) (Joint.disabled_le p)))
  refine Pruning.combine _ _ (fun P ↦ avg (err P)) _ fun P ↦ ?_
  refine Pruning.combine _ _ (err P) _ fun π ↦ ?_
  refine (avg_mono fun w ↦ forget _ _ _).trans ?_
  rw [avg_comm]
  refine le_trans (Pruning.combine _ _ (fun _ ↦ err P π) _ ?_) (add_le_add le_rfl (avg_const _).le)
  intro R
  exact (avg_mono (Joint.lift_restricted π p P R us uv m b)).trans
    ((avg_add _ _).trans_le (add_le_add (hh P π R) le_rfl))

/-- **The frozen game from any pruned estimate `pr`**, with the cut paid twice inside the
amplitude: `(√pr + S + 2^-46 + c)^2 + 2^-68 + publicLoss`. -/
theorem frozen_le_split {S c pr : ℝ≥0∞}
    (hc : ∀ π Pw T y f, Good π p Pw T y f →
      avg (compressed π p Pw T y f us uv m b) ^ (2⁻¹ : ℝ) ≤
        prunedAt π p Pw T y f us uv m b ^ (2⁻¹ : ℝ) + S)
    (hh : ∀ Pw π R, avg (Joint.restricted π p Pw R us uv m b) ≤
      (avg (Joint.bare π p Pw R us uv m b) ^ (2⁻¹ : ℝ) + c)^2)
    (hp : prunedWin p us uv m b ≤ pr) :
    avg (frozenWin p b) ≤
      (pr ^ (2⁻¹ : ℝ) + S + (2^46)⁻¹ + c)^2 + (2^68)⁻¹ + publicLoss p := by
  have hr := (Compare.root_mono ((compressed_le_cut p us uv m b hc).trans
    (add_le_add (pow_le_pow_left' (add_le_add (Compare.root_mono hp) le_rfl) 2) le_rfl))).trans
    (Curves.root_sq_add_le _ _)
  rw [Curves.root_inv_pow' 46 92 rfl] at hr
  exact (frozen_le_monitored p us uv m b).trans (add_le_add
    ((monitored_le_grouped p us uv m b hh).trans (add_le_add
      (pow_le_pow_left' (add_le_add hr le_rfl) 2) le_rfl)) le_rfl)

end leanSphincs.QuantumGame.Parallel.Qrpm
