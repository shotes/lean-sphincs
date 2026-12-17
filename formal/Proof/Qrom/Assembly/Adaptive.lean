module

public import Proof.Quantum.StaticWave.BoundaryPlan
public import Proof.Qrom.Assembly.StagedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.Graph
  Security.GraphView Security.PrunedGraph Concrete _root_.Quantum _root_.Quantum.Qrom
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

section decoder
variable [Params]

abbrev Values := GraphSigner.Field (fun _ : Graph.Act ↦ DigestResponse)

open scoped Classical in
noncomputable def label (sur : Fin maxLayerHeight → Digest) (s : Position) : Fetch Values HashOutput :=
  if h : active s then Fetch.one (.inl ⟨s, h⟩) Graph.out else Fetch.const (initialLabels sur s)

theorem label_get (sur : Fin maxLayerHeight → Digest) (v : Graph.Act → DigestResponse)
    (T : Table) (s : Position) :
    (label sur s).get (assign v T) = Graph.labels sur v s := by
  unfold label Graph.labels
  split <;> rfl

theorem label_public (sur : Fin maxLayerHeight → Digest) (s : Position) (c : Chunks.Loc) :
    Sum.inr c ∉ (label sur s).need := by
  unfold label
  split <;> simp [Fetch.one, Fetch.const]

end decoder

variable (p : Profile) (P : Word) (T : Table) (R : Bases) (b : Adversary OnlyH)
  (v : @Graph.Act p.params → DigestResponse)

noncomputable def schedule : @Plan p.params _ (@Values p.params) :=
  letI := p.params
  (secretReader (Chunks.shakeBytes_profile p)
    (label (Graph.surT (Wots.shakeTable P T) Wots.privSeed))).plan

noncomputable def adaptive :
    QComp (@Circuit _ (@Values p.params) p.params) U U (Output × Bool) :=
  letI := p.params
  (boundary (fun _ : Graph.Act ↦ DigestResponse)).next fun t ↦
    run p P t R (schedule p P t) b (par p P t) (Surrogates.nodes p t).flatten

theorem adaptive_legal : Legal (adaptive p P R b) := by
  let _ := p.params
  exact Fetch.legal _ fun _ ↦ run_legal ..

/-- No value of the private expansion except the boundary stream occurs in the outer
program. The other words are available only through the plan's reveal instructions. -/
theorem run_congr (T' : Table) (h : T' Surrogates.slot = T Surrogates.slot) :
    run p P T' R (schedule p P T') b (par p P T') (Surrogates.nodes p T').flatten =
      run p P T R (schedule p P T) b (par p P T) (Surrogates.nodes p T).flatten := by
  let _ := p.params
  have hp : par p P T' = par p P T := par_congr p P T T'
  have hs : schedule p P T' = schedule p P T := by
    unfold schedule
    rw [surrogate_congr p P T h]
  rw [hp, hs, nodes_congr p T h]
  have he (pk m σ : Bytes) : Gen.verify (progHashes P T' R) pk m σ =
      Gen.verify (progHashes P T R) pk m σ := verify_eq_of_hash rfl _ _ _
  simp only [run, play, he]

theorem adaptive_erases (L : Hw DigestResponse Address) :
    letI := p.params
    Erases L (assign v T) (adaptive p P R b)
      (graphQ p b P T R (P.toList ++ Graph.rootV p v)
        (Graph.labels (Graph.surT (Wots.shakeTable P T) Wots.privSeed) v)) := by
  let _ := p.params
  let sur := Graph.surT (Wots.shakeTable P T) Wots.privSeed
  let Y := Graph.labels sur v
  refine Fetch.erases _ ?_
  rw [run_congr p P T R b _ (boundary_get T v)]
  have hr : Graph.rootV p v = bytesLE hashBytes (publicData Y).root := by
    rw [Graph.rootV, Graph.take_bytesLE]
    exact congrArg (fun o ↦ bytesLE hashBytes (truncateHash o))
      (Graph.labels_active sur v Graph.rootAct).symm
  rw [hr]
  exact run_erases p P T R Y (schedule p P T) (assign v T) L b
    (implements_secret (Chunks.shakeBytes_profile p) (label sur) P T v Y (label_get sur v T))

/-- Runtime 1 with records: no `T` or `v` in the program, only in its realization. -/
noncomputable def adaptiveWin (m : @Selector.Memory p.params) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R DigestResponse Address ((Graph.Tg p P T).toLazy.hwOf v) (∅, m)).evalDist₂
    .instruments (realizeT (assign v T) (adaptive p P R b)) (SubState.basis ()) Won

theorem rankedWin_le_adaptive (m : @Selector.Memory p.params) :
    Graph.rankedWin p b ≤
    letI := p.params
    avg fun P ↦ avg fun T ↦ avg fun R ↦ avg fun v ↦ adaptiveWin p P T R b v m := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine (rankedWin_le_runtime1 () p b).trans (le_of_eq ?_)
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ avg_congr fun v ↦ ?_
  exact congrArg (· Won) ((adaptive_erases p P T R b v ((Graph.Tg p P T).toLazy.hwOf v)).law
    (∅, m) (SubState.basis ())).symm

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
