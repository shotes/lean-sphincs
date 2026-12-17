module

public import Proof.Qrom.Assembly.PrunedPlay
public import Proof.Qrom.Assembly.PriorCost

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates PriorGrade QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable (p : Profile) (P : Word) (w : @World p.params) {b : Adversary OnlyH} {q : ℕ}

theorem setup_cost :
    letI := p.params
    IFreeM.IsChargeBound (setup p P w) (portCharge (priorCost nonDigest)) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_prior_cost p P U w none) fun _ ↦ ?_
  all_goals exact fetch_cost_get w _ _ rfl (IFreeM.isChargeBound_pure _ _)

noncomputable def scanAmp (q : ℕ) : ℝ≥0∞ :=
  p.limit * Grades.priorRate (q + 2^46) (limit p) ^ (2⁻¹ : ℝ)

theorem scanAmp_le (q : ℕ) : scanAmp p q ≤ (Curves.Qrom.budget p q).scan := by
  change scanAmp p q ≤ Grades.priorBudget p.limit (q + 2^46) (limit p)
  unfold scanAmp Grades.priorBudget
  exact mul_le_mul_right (Compare.root_mono (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 4))) _

theorem pruned_at_bound (hb : Bounded b q p.limit) :
    letI := p.params
    letI : MeasurableSpace (Output × Bool) := ⊤
    avg (fun R ↦ (Cut.play hPort oracle w (issue p P w) (judge p P w) R (user p P w b)).outcomeMeasure
      (entry p P w) Won) ^ (2⁻¹ : ℝ) ≤ prunedAt p P w b ^ (2⁻¹ : ℝ) + scanAmp p q := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  let pk := publicBytes p P w ++ (Surrogates.nodes p (tab w)).flatten
  have hq : IFreeM.IsChargeBound (user p P w b) (charge direct) q :=
    charge_logSigns _ [] (hb pk).1
  have hs : IFreeM.IsChargeBound (user p P w b) (charge signing) p.limit :=
    charge_logSigns _ [] (hb pk).2
  have hl : 0 + 1*q + (limit p + numLayers * 2^19)*p.limit ≤ q + 2^46 := by
    rw [Nat.zero_add, one_mul, Nat.mul_comm _ p.limit]
    exact Nat.add_le_add_left ((Nat.le_add_right _ 920).trans (all_requests p)) _
  exact Cut.from_setup hPort oracle w (issue p P w) (judge p P w) Won
    (clear (par p P (tab w)) (data p P w) (limit p)) MeasurableSpace.measurableSet_top
    (growth_nonDigest empty) (d := 1) (fun _ ↦ le_rfl)
    (fun u ↦ publish_prior_cost p P (fun _ ↦ u) w)
    (clear_bound _ _ _ (q + 2^46)) (setup p P w) (setup_cost p P w) (user p P w b) hq hs hl
    ((SubState.basis ()).prod oracle.init) (supportedOn_init nonDigest empty (SubState.basis ()).matrix)

/-- Taking the square root after all three averages avoids any worst-case claim
about an adversarially selected trace, hidden assignment or randomizer. -/
theorem empty_bound (hb : Bounded b q p.limit) :
    emptyWin p b ^ (2⁻¹ : ℝ) ≤ prunedWin p b ^ (2⁻¹ : ℝ) + scanAmp p q := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine Cut.root_shift _ _ _ fun P ↦ ?_
  let f := fun R w ↦ oracle.evalDist₂ .instruments (realizeT w (programmed p P R b))
    (SubState.basis ()) Won
  change avg (fun R ↦ avg (f R)) ^ (2⁻¹ : ℝ) ≤ (avg fun w ↦ prunedAt p P w b) ^ (2⁻¹ : ℝ) + _
  rw [avg_comm f]
  refine Cut.root_shift _ _ _ fun w ↦ ?_
  have h := avg_congr (fun R ↦ law_factor p P w b R)
  exact (Compare.root_mono h.le).trans (pruned_at_bound p P w hb)

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
