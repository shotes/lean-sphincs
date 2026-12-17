module

public import Proof.Qrom.Assembly.WindowFree
public import Proof.Qrom.Assembly.InitialReserve
public import Proof.Quantum.StaticWave.Interaction
public import Proof.Quantum.StaticWave.SectorPlay

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open IPFunctor Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open leanSphincs.Quantum.Selection (xorTable)
open scoped ENNReal Classical

section param

variable [Params]

noncomputable local instance storeDec : DecidableEq (Finset Coord × Selector.Memory) :=
  let _ : DecidableEq Coord := inferInstance
  let _ : DecidableEq Selector.Memory := inferInstance
  inferInstance

theorem off_trials (T : Finset Address) (i : Machine.Port) (hi : trialCharge T i = 0) :
    Sector.OffSector (Finset Coord × Selector.Memory) T i := by
  rcases i with ((i|c)|r)
  · trivial
  · cases c <;> first | trivial | simpa [Sector.OffSector, Sector.ProgOff, trialCharge] using hi
  · trivial

end param

attribute [local instance] storeDec

variable (p : Profile) (P : Word) (w : @World p.params) (b : Adversary OnlyH)

theorem clear_preserves (A : QReg) (m : Req) (u : Word) :
    letI := p.params
    Sector.SecInvariant (trialSet p P w) (clear (par p P (tab w)) (data p P w) (limit p) A m u) := by
  let _ := p.params
  rw [clear_trialData]
  exact fun x y h ↦ clear_outside_trials _ _ _ _ _ _ x y h.2.1 h.2.2.2

theorem sector_weight (i : ↥(trialSet p P w) → DigestResponse) :
    letI := p.params
    Cut.wt (Sector.cut (trialSet p P w) (Sector.extendFn _ i) (entry p P w)) ≤
      (Fintype.card (↥(trialSet p P w) → DigestResponse) : ℝ≥0∞)⁻¹ := by
  let _ := p.params
  have h := Sector.weight_start (X := DigestResponse) (Z := Address) (S := Coord)
    (M := Selector.Memory) empty (trialSet p P w) (trialCharge (trialSet p P w))
    (off_trials (trialSet p P w)) (setup p P w) (setup_free p P w) i
  unfold Sector.start at h
  unfold entry oracle
  exact h

noncomputable def played (ρ : SubState (U × @Store p.params)) :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  Cut.pruned hPort oracle w (issue p P w) (judge p P w) Won
    (clear (par p P (tab w)) (data p P w) (limit p)) (user p P w b) (fun _ ↦ none) ρ

theorem played_payoff : Cut.Payoff (played p P w b) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  exact Cut.pruned_payoff hPort oracle w (issue p P w) (judge p P w) Won _
    MeasurableSpace.measurableSet_top (user p P w b) (fun _ ↦ none)

theorem split_play :
    letI := p.params
    prunedAt p P w b = ∑' i : ↥(trialSet p P w) → DigestResponse,
      played p P w b (Sector.cut (trialSet p P w) (Sector.extendFn _ i) (entry p P w)) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  have h := Sector.play_start (X := DigestResponse) (Z := Address) (S := Coord)
    (M := Selector.Memory) (D := Val) empty (trialSet p P w) (trialCharge (trialSet p P w))
    (off_trials (trialSet p P w)) (setup p P w) (setup_free p P w) hPort w
    (issue p P w) (judge p P w) Won (clear (par p P (tab w)) (data p P w) (limit p))
    MeasurableSpace.measurableSet_top (fun m E e u ↦ issue_free p P w m E e u)
    (judge_free p P w) (clear_preserves p P w) (user p P w b) (fun _ ↦ none)
  unfold Sector.start at h
  unfold prunedAt played entry oracle
  exact h

/-- The complete static failure mass is paid once, even for adaptive signers. -/
theorem integrate_sectors (q : ℕ)
    (h : letI := p.params
      ∀ H : Digests, Commit.Committed (par p P (tab w)) (trialData p P w) (xorTable H) →
      let ρ := Sector.cut (trialSet p P w) H (entry p P w)
      played p P w b ρ ^ (2⁻¹ : ℝ) ≤ chargeH p q * Cut.wt ρ ^ (2⁻¹ : ℝ)) :
    prunedAt p P w b ≤ (Curves.Qrom.budget p q).event := by
  let _ := p.params
  rw [split_play]
  let T := trialSet p P w
  let extend : (↥T → DigestResponse) → Digests := Sector.extendFn T
  have hc := committed_average p (par p P (tab w)) (trialData p P w) extend
    (fun f z ↦ Sector.extendFn_of_mem f z.2)
  apply le_trans _ (chargeH_le p q)
  refine sum_weighted (sector_weight p P w) ?_ ?_ hc
  · exact fun _ ↦ (played_payoff p P w b).le _
  · exact fun i hi ↦ h (extend i) hi

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
