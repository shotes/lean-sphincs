module

public import Proof.Qrpm.Assembly.RecordGame
public import Proof.Qrpm.Assembly.GraphKey
public import Proof.Qrpm.Assembly.PublishPath

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphKey

open Paths Core GraphLabels Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Security.PrunedGraph Concrete Completeness _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Model
open scoped ENNReal

section rows

variable [Params]

open scoped Classical in
/-- Only the kept levels of the top tree. In particular no chain input appears here. -/
noncomputable def topRows : Finset Paths.Slot :=
  insert (.inl (lastR Qrom.Graph.rootPos)) (Finset.univ.filter fun s ↦
    ∃ (z : ℕ) (h : z ≤ maxLayerHeight) (i : Fin (2 ^ maxLayerHeight)),
      z ≤ keptHeight topLayer ∧ i.val < 2 ^ (keptHeight topLayer - z) ∧
      s = .inl (lastR (GraphCorrectness.treePosition topLayer rootTree z h i)))

noncomputable def restrictKey (w : RevealVals Val topRows) (r : Round) : X :=
  if h : Sum.inl r ∈ topRows then w ⟨.inl r, h⟩ else 0

theorem restrictKey_apply (y : Round → X) (f : JointKey) {r : Round} (h : Sum.inl r ∈ topRows) :
    restrictKey (restrictTo topRows (assignment y f)) r = y r := by
  rw [restrictKey, dite_eq_left h]
  rfl

end rows

variable {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (P : Word) (T : Table) (R : Bases)
  (π : Equiv.Perm (X × Z)) (y : @Round p.params → X) (f : JointKey)

theorem restrict_kept :
    letI := p.params
    keptBytes p P T (restrictKey (restrictTo topRows (assignment y f))) = keptBytes p P T y := by
  let _ := p.params
  unfold keptBytes
  refine List.map_congr_left fun z hz ↦ List.map_congr_left fun i hi ↦ ?_
  have e := List.mem_range.mp hz
  have g := List.mem_range.mp hi
  unfold keptLab
  split
  · rename_i h
    have hm : Sum.inl (lastR (GraphCorrectness.treePosition topLayer rootTree z h.1 ⟨i, h.2⟩)) ∈
        topRows := by
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, h.1, ⟨i, h.2⟩,
        ?_, ?_, rfl⟩)
      · rw [keptHeight_top]; omega
      · rw [keptHeight_top]; exact g
    rw [lab, lab, restrictKey_apply y f hm]
  · rfl

theorem restrict_sk :
    letI := p.params
    skOf p P T (restrictKey (restrictTo topRows (assignment y f))) = skOf p P T y := by
  let _ := p.params
  have hm : Sum.inl (lastR Qrom.Graph.rootPos) ∈ topRows := Finset.mem_insert_self ..
  rw [skOf, skOf, restrict_kept, rootBytes, rootBytes, restrictKey_apply y f hm]

abbrev Mark (M : Type) := KeccakState → X × Z → M → Option X → M

/-- No table value enters this program as a parameter. A read of the top rows constructs the
key; the verification circuit uses the unextended public key. -/
noncomputable def keyCircuit (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) :
    @QComp (@Circuit p.params M) U U (Output × Bool) :=
  letI := p.params
  revealThen _ topRows fun w ↦
    let sk := skOf p P T (restrictKey w.1)
    recorded (QuantumComp₂.pure ())
      (fun _ ↦ P.toList ++ sk.root ++ (Surrogates.nodes p T).flatten)
      (fun _ m B ↦ tag π B (us m) (signProg p P T sk m (base (R m))))
      (fun _ g ↦ tag π U (uv g) (verifyProg P T (P.toList ++ sk.root) g))
      ((simCompiler π).compile b)

theorem keyCircuit_erases (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) :
    letI := p.params
    Erases (frozen (material p P T) π y f) (assignment y f)
      (keyCircuit p P T R π us uv b) (keyGame p P T R π y b) := by
  let _ := p.params
  unfold keyCircuit
  refine Erases.reveal _ (fun w ↦ recorded (QuantumComp₂.pure ())
    (fun _ ↦ P.toList ++ (skOf p P T (restrictKey w)).root ++ (Surrogates.nodes p T).flatten)
    (fun _ m B ↦ tag π B (us m) (signProg p P T (skOf p P T (restrictKey w)) m (base (R m))))
    (fun _ g ↦ tag π U (uv g) (verifyProg P T (P.toList ++ (skOf p P T (restrictKey w)).root) g))
    ((simCompiler π).compile b)) ?_
  rw [restrict_sk]
  exact recorded_erases (.pure ()) (fun _ m B ↦ tag_erases _ _ π B (us m) _)
    (fun _ g ↦ tag_erases _ _ π U (uv g) _) _ _

noncomputable def recordWin (m₀ : M) (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  avg fun P : Word ↦ avg fun T : Table ↦ avg fun R : Bases ↦
    avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ avg fun f : JointKey ↦
      flag (Function.Injective (capAt (material p P T) π y f)) *
        (runtime1R X Z (frozen (material p P T) π y f) (∅, m₀)).evalDist₂ .instruments
          (realizeT (assignment y f) (keyCircuit p P T R π us uv b)) (SubState.basis ())
            {x | x.2 = true ∧ fresh x.1}

theorem keyWin_eq_recordWin (m₀ : M) (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) :
    keyWin () p b = recordWin p m₀ us uv b := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  refine avg_congr fun P ↦ avg_congr fun T ↦ avg_congr fun R ↦ avg_congr fun π ↦
    avg_congr fun y ↦ avg_congr fun f ↦ ?_
  exact congrArg (_ * ·) (congrArg (· {x | x.2 = true ∧ fresh x.1})
    ((keyCircuit_erases p P T R π y f us uv b).law (∅, m₀) (SubState.basis ())).symm)

theorem keyCircuit_disc (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) :
    Disc (keyCircuit p P T R π us uv b) ∅ := by
  let _ := p.params
  unfold keyCircuit
  refine disc_revealThen _ _ _ fun w ↦ ?_
  unfold recorded
  refine disc₂_bind _ _ (by trivial) fun _ L _ ↦ ?_
  refine disc₂_bind _ _ (disc_mono _ (Finset.empty_subset L) (disc_template id
    (fun _ _ ↦ disc_readLift _ _) _)) fun _ L' _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact disc₂_bind _ _ (disc_readLift _ L') fun _ _ _ ↦ trivial

theorem keyCircuit_keeps (us : Req → Mark M) (uv : F → Mark M) (b : Adversary Ports) :
    KeepsLab (keyCircuit p P T R π us uv b) := by
  let _ := p.params
  unfold keyCircuit
  refine keepsLab_revealThen _ _ fun w ↦ ?_
  unfold recorded
  refine keepsLab₂_bind _ _ (by trivial) fun _ ↦ ?_
  refine keepsLab₂_bind _ _ (keeps_template id (fun _ _ ↦ keepsLab_readLift _) _) fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact keepsLab₂_bind _ _ (keepsLab_readLift _) fun _ ↦ trivial

theorem rpmWin_le_recordWin (m₀ : M) (us : Req → Mark M) (uv : F → Mark M)
    {q : ℕ} {a : Adversary Ports} (ha : Bounded a q p.limit) :
    ∃ b : Adversary Ports, Bounded b q p.limit ∧ rpmWin p a ≤
      ((recordWin p m₀ us uv b + (2^358)⁻¹ + windowLoss p) ^ (2⁻¹ : ℝ) +
        (8*q + 2^34) / 2^128) ^ 2 := by
  obtain ⟨b, hb, h⟩ := rpmWin_le_keyWin () p ha
  exact ⟨b, hb, by rwa [keyWin_eq_recordWin p m₀ us uv] at h⟩

end leanSphincs.QuantumGame.Qrpm.GraphKey
