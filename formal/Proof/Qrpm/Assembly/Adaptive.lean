module

public import Proof.Quantum.StaticWave.BoundaryPlan
public import Proof.Qrpm.Assembly.StagedGame

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

section decoder
variable [Params]

abbrev Values := GraphSigner.Field Val

noncomputable def label (sur : Fin maxLayerHeight → Digest) (s : Position) : Fetch Values HashOutput :=
  if active s then Fetch.one (.inl (.inl (lastR s))) out256 else Fetch.const (initialLabels sur s)

theorem label_public (sur : Fin maxLayerHeight → Digest) (s : Position) (c : Qrom.Assembly.Chunks.Loc) :
    Sum.inr c ∉ (label sur s).need := by
  unfold label
  split <;> simp [Fetch.one, Fetch.const]

end decoder

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (b : Adversary Ports) (y : @Round p.params → X) (f : JointKey)

theorem label_get (s : @Position p.params) :
    letI := p.params
    (label (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed) s).get
      (assign (V := Val) (assignment y f) T) = lab (material p P T) y s := by
  let _ := p.params
  rw [lab, label]
  split
  · rename_i h
    rw [material_active p P T _ h]; rfl
  · rename_i h
    rw [material_inactive p P T _ h]; rfl

noncomputable def schedule : @Plan p.params _ (@Values p.params) :=
  letI := p.params
  (secretReader (Qrom.Assembly.Chunks.shakeBytes_profile p)
    (label (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed))).plan

/-- This template receives neither the structural rate vector, the hardwire keys nor the
expansion streams. They are inputs to `realizeT`, not to the program. -/
noncomputable def adaptive : QComp (Kit (@Values p.params) M) U U (Output × Bool) :=
  letI := p.params
  (boundary Val).next fun t ↦ run π p P t R (schedule p P t) us uv b (material p P t).P
    (Surrogates.nodes p t).flatten

theorem adaptive_legal : Legal (adaptive π p P R us uv b) := by
  let _ := p.params
  exact Fetch.legal _ fun _ ↦ run_legal ..

theorem run_congr (T' : Table) (h : T' Surrogates.slot = T Surrogates.slot) :
    letI := p.params
    run π p P T' R (schedule p P T') us uv b (material p P T').P (Surrogates.nodes p T').flatten =
      run π p P T R (schedule p P T) us uv b (material p P T).P (Surrogates.nodes p T).flatten := by
  let _ := p.params
  have hp : (material p P T').P = (material p P T).P := par_congr p P T T'
  have hs : schedule p P T' = schedule p P T := by
    unfold schedule
    rw [surrogate_congr p P T h]
  rw [hp, hs, nodes_congr p T h]
  have he (pk : Bytes) (g : F) : verifyProg P T' pk g = verifyProg P T pk g :=
    verify_eq_of_hash (H := hashesP zeroBases P T') (H' := hashesP zeroBases P T) rfl _ _ _
  simp only [run, play, he]

theorem adaptive_erases (L : Hw X Z) :
    letI := p.params
    Erases L (assign (V := Val) (assignment y f) T) (adaptive π p P R us uv b)
      (graphGame p P T R π y b) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [run_congr π p P T R us uv b _ (boundary_get T (V := Val) (assignment y f))]
  refine run_erases π p P T R (schedule p P T) us uv b _ L y ?_
  have hi := implements_secret (V := Val) (Qrom.Assembly.Chunks.shakeBytes_profile p)
    (label (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed)) P T (assignment y f)
    (lab (material p P T) y) (label_get p P T y f)
  suffices he : schedule p P T =
      @Reader.plan _ (fun a b ↦ instDecidableEqSum a b) _ p.params
        (secretReader (V := Val) (Qrom.Assembly.Chunks.shakeBytes_profile p)
          (label (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed))) by
    rw [he]
    exact hi
  unfold schedule
  congr 1
  exact Subsingleton.elim _ _

variable (m : M)

noncomputable def adaptiveWin : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R X Z (frozen (material p P T) π y f) (∅, m)).evalDist₂ .instruments
    (realizeT (assign (V := Val) (assignment y f) T) (adaptive π p P R us uv b))
    (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}

theorem graphRun_eq : graphRun () p (P,T) R π y f b = adaptiveWin π p P T R us uv b y f m := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  exact congrArg (fun μ : MeasureTheory.Measure (Output × Bool) ↦ μ {x | x.2 = true ∧ fresh x.1})
    ((adaptive_erases π p P T R us uv b y f (frozen (material p P T) π y f)).law
      (∅, m) (SubState.basis ())).symm

theorem cleanWin_le_adaptive (w : Word × Table) :
    letI := p.params
    cleanWin p b w ≤
    avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ flag (¬ publicHit p w y) *
      avg fun f : JointKey ↦ flag (Function.Injective (capAt (material p w.1 w.2) π y f)) *
        avg fun R : Bases ↦ adaptiveWin π p w.1 w.2 R us uv b y f m := by
  let _ := p.params
  refine (cleanWin_le_cleanRun () p b w).trans (le_of_eq (avg_congr fun π ↦ avg_congr fun y ↦ ?_))
  refine congrArg (flag (¬ publicHit p w y) * ·) (avg_congr fun f ↦ ?_)
  exact congrArg (flag (Function.Injective (capAt (material p w.1 w.2) π y f)) * ·)
    (avg_congr fun R ↦ graphRun_eq π p w.1 w.2 R us uv b y f m)

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
