module

public import Proof.Qrpm.Assembly.SingleWiring
public import Proof.Qrpm.Assembly.SingleHybrid
public import Proof.Qrpm.Assembly.PrunedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open IPFunctor Paths Core GraphCost GraphLabels Load Spec Private Stopped StaticWave QuantumBridge
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (m : M) (b : Adversary Ports)

noncomputable def restricted (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R X Z (layer π p P w) (∅, m)).evalDist₂ .instruments
    (realizeT w (programmed π p P R us uv b)) (SubState.basis ()) Pruning.Won

noncomputable def bare (w : @World p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtimeR (∅, m)).evalDist₂ .instruments (realizeT w (programmed π p P R us uv b))
    (SubState.basis ()) Pruning.Won

/-- Pay only for a collision of one-payload labels in the two downstream masks. -/
theorem lift_restricted (w : @World p.params) :
    letI := p.params
    programmedWin π p P (table w) R us uv b (ys w) (fs w) m ≤
      restricted π p P R us uv m b w + flag (¬enabled π p P w) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  by_cases h : enabled π p P w
  · unfold programmedWin restricted layer
    rw [assign_world, ite_eq_left h]
    exact le_self_add
  · rw [flag_true h]
    refine le_trans ?_ le_add_self
    exact (MeasureTheory.measure_mono (Set.subset_univ Pruning.Won)).trans
      (DSubInstrument.outcomeMeasure_apply_univ_le_one _ _)

instance nonemptyVal [Params] : ∀ i : Paths.Slot, Nonempty (Val i)
  | .inl _ => ⟨(0 : X)⟩
  | .inr _ => ⟨(0 : Z)⟩

noncomputable def hiddenAmp (q : ℕ) :=
  Mass.hybTermS q ((2 : ℝ≥0∞)^160)⁻¹ (graphReads p * ((2 : ℝ≥0∞)^160)⁻¹)

/-- The clean hardware comparison operates before any projections. This includes
all six-call queries and every signing and verification read in `graphReads`. -/
theorem hybrid {q : ℕ} (hb : Bounded b q p.limit) :
    avg (restricted π p P R us uv m b) ≤
      (avg (bare π p P R us uv m b) ^ (2⁻¹ : ℝ) + hiddenAmp p q)^2 := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine Mass.single_hybrid (∅,m) (programmed π p P R us uv b)
    (programmed_legal π p P R us uv b).disc q (graphReads p)
    (programmed_sponge π p P R us uv hb) (programmed_reads π p P R us uv hb)
    (valid π p P) ?_ _ _ _ _ (sources π p P M) (layer π p P) (covers π p P) Pruning.Won
    MeasurableSpace.measurableSet_top
  intro w
  refine (programmed_witnessed π p P R us uv b m w (SubState.basis ()).matrix).mono _ ?_
  exact fun _ _ _ h hi a hn ↦ Classical.byContradiction fun ha ↦ hn (h hi a ha)

theorem hiding_le (q : ℕ) : hiddenAmp p q ≤ 12 * q / 2^80 + (2^42 : ℝ≥0∞)⁻¹ := by
  rw [hiddenAmp, Mass.hybTermS_struct_keccak, div_eq_mul_inv]
  exact add_le_add le_rfl (Qrom.Mass.read_amp_le_budget p q (c := graphReads p)
    ((Nat.le_add_right _ 38).trans ((graphReads_add_le p).trans
      (Nat.pow_le_pow_right (by decide) (by decide)))))

theorem disabled_le : avg (fun π : Equiv.Perm (X × Z) ↦ avg fun w : @World p.params ↦
    flag (¬enabled π p P w)) ≤ ((2 : ℝ≥0∞)^68)⁻¹ := by
  let _ := p.params
  rw [avg_comm]
  exact avg_le fun w ↦ unique_bad p (param p P) (fs w)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
