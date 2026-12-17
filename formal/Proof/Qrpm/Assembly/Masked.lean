module

public import Proof.Qrpm.Assembly.Loaded

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec QuantumBridge Private Stopped StaticWave MeasureTheory _root_.Quantum Paths
open scoped ENNReal

/-- The static layout test may depend on the masks: it is part of the
observable, not an extra assumption on the independently drawn coordinates. -/
private theorem mask_le {D Y I : Type} [Fintype D] [DecidableEq D]
    [Fintype Y] [AddCommGroup Y] [Fintype I] [DecidableEq I]
    (A : MaskTable I D Y) (F : (D → Y) → ℝ≥0∞) (hF : ∀ h, F h ≤ 1) :
    avg F ≤ (avg fun y ↦ flag (A.Inj y) * avg fun h ↦ F (A.fillV y h)) +
      avg fun y ↦ flag (¬A.Inj y) := by
  rw [← A.avg_mask_fn, ← A.avg_flag_not_tab, ← avg_add]
  refine avg_mono fun h ↦ ?_
  by_cases hi : A.Inj (A.tab h)
  · simp [hi]
  · simpa only [flag_false hi, zero_mul, zero_add, flag_true hi] using hF h

variable (p : Profile) (a : Adversary Ports)

noncomputable def test (θ : Sample) : ℝ≥0∞ := flag (regular p θ) * mass p a θ

theorem test_le (θ : Sample) : test p a θ ≤ 1 := by
  unfold test
  by_cases hr : regular p θ
  · rw [flag_true hr, one_mul]
    exact mass_le p a θ
  · simp [hr]

noncomputable def masked (w : Word × Table) (M : @Mat p.params) : ℝ≥0∞ :=
  letI := p.params
  avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
    let A := Paths.table M π k k'
    avg fun y ↦ flag (A.Inj y) * avg fun h ↦ test p a (w, (A.fillV y h, k, k'), π)

theorem loaded_le (M : Word × Table → @Mat p.params) :
    loaded p a ≤ (avg fun w ↦ masked p a w (M w)) + avg fun w ↦ @maskBad p.params (M w) := by
  let _ := p.params
  unfold loaded
  rw [avg_prod, ← avg_add]
  refine avg_mono fun w ↦ ?_
  change avg (fun z : SpongeKeys X Z × Equiv.Perm (X × Z) ↦ test p a (w, z)) ≤ _
  rw [avg_prod, avg_comm]
  unfold masked maskBad
  rw [← avg_add]
  refine avg_mono fun π ↦ ?_
  rw [avg_prod (fun t : SpongeKeys X Z ↦ test p a (w, t, π)), avg_comm, avg_prod,
    ← avg_add]
  refine avg_mono fun k ↦ ?_
  rw [← avg_add]
  exact avg_mono fun k' ↦ mask_le (Paths.table (M w) π k k')
    (fun h ↦ test p a (w, (h, k, k'), π)) (fun _ ↦ test_le p a _)

end leanSphincs.QuantumGame.Qrpm.Load
