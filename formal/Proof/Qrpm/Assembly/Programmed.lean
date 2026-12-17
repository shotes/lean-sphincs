module

public import Proof.Qrpm.Assembly.Install

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (R : Bases) (us : Req → Mark M) (uv : F → GraphKey.Mark M)
  (b : Adversary Ports) (y : @Round p.params → X) (f : JointKey)

noncomputable def publishSign : Answer (Kit (@Values p.params) M) :=
  letI := p.params
  fun m B ↦ publishing (schedule p P T) (material p P T).P (ask π (us m) B) (Option.map encSignature)
    (fun a g ↦ install π p P T B (some (a,g))) (2^19) (leanSphincs.Quantum.Truncation.scanCutoff p)
      (base (R m)) (decMessage m)

noncomputable def start : QComp (Kit (@Values p.params) M) U U (Output × Bool) :=
  letI := p.params
  (install π p P T U none).bind fun _ ↦ (schedule p P T).initial.next fun d ↦
    let pk := P.toList ++ bytesLE hashBytes d.root
    recorded (QuantumComp₂.pure ()) (fun _ ↦ pk ++ (Surrogates.nodes p T).flatten)
      (fun _ ↦ publishSign π p P T R us)
      (fun _ g ↦ tag π U (uv g) (verifyProg P T pk g)) ((simCompiler π).compile b)

noncomputable def programmed : QComp (Kit (@Values p.params) M) U U (Output × Bool) :=
  letI := p.params
  (boundary Val).next fun t ↦ start π p P t R us uv b

theorem publishSign_legal (m : Req) (B : QReg) : Legal (publishSign π p P T R us m B) := by
  let _ := p.params
  exact publishing_legal _ _ _ _ _ _ _ (port := ask π (us m) B)
    (fun _ ↦ ⟨disc_readLift _ _, keepsLab_readLift _⟩) (fun _ _ ↦ install_legal ..)

theorem programmed_legal : Legal (programmed π p P R us uv b) := by
  let _ := p.params
  refine Fetch.legal _ fun t ↦ (install_legal π p P t U none).bind fun _ ↦ Fetch.legal _ fun d ↦ ?_
  refine Legal.bind (legal_pure _) fun _ ↦ ?_
  refine Legal.bind ⟨disc_template id (fun m B ↦ (publishSign_legal π p P t R us m B).disc) _,
    keeps_template id (fun m B ↦ (publishSign_legal π p P t R us m B).keeps) _⟩ fun _ ↦ ?_
  rw [QuantumComp₂.map_eq_bind_pure]
  exact Legal.bind ⟨disc_readLift _ _, keepsLab_readLift _⟩ fun _ ↦ legal_pure _

theorem start_congr {t : Table} (h : t Surrogates.slot = T Surrogates.slot) :
    start π p P t R us uv b = start π p P T R us uv b := by
  let _ := p.params
  have hp : (material p P t).P = (material p P T).P := par_congr p P T t
  have hs : schedule p P t = schedule p P T := by
    unfold schedule
    rw [surrogate_congr p P T h]
  have he (pk : Bytes) (g : F) : verifyProg P t pk g = verifyProg P T pk g :=
    verify_eq_of_hash (H := hashesP zeroBases P t) (H' := hashesP zeroBases P T) rfl _ _ _
  have hsign : publishSign π p P t R us = publishSign π p P T R us := by
    funext m B
    simp only [publishSign, hp, hs, install_congr (M := M) π p P T _ h]
  simp only [start, hsign, he, hs, nodes_congr p T h, install_congr (M := M) π p P T _ h]

theorem correct :
    letI := p.params
    let mat := material p P T
    let Y := lab mat y
    Implements (schedule p P T) mat.P (assign (V := Val) (assignment y f) T)
      (publicData Y) (HiddenGraph.coordinates mat.ots mat.fts Y) := by
  let _ := p.params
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

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))
include hi in
theorem publishSign_erases (m : Req) (B : QReg) :
    letI := p.params
    Erases (frozen (material p P T) π y f) (assign (V := Val) (assignment y f) T)
      (publishSign π p P T R us m B)
      (compile (blockRead π B) (request p P T R (lab (material p P T) y) m)) := by
  let _ := p.params
  exact publishing_erases _ _ _ _ _ _ _ (correct p P T y f)
    (fun x ↦ (ask_faithful π _ _ (us m) B x).erase) (fun _ _ ↦ install_erases_rows π p P T B y f hi _)

include hi in
theorem programmed_erases :
    letI := p.params
    Erases (frozen (material p P T) π y f) (assign (V := Val) (assignment y f) T)
      (programmed π p P R us uv b) (graphGame p P T R π y b) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [start_congr π p P T R us uv b (boundary_get T (V := Val) (assignment y f))]
  refine install_erases (install_erases_rows π p P T U y f hi none) (Fetch.erases _ ?_)
  rw [(correct p P T y f).root, root_from_labels]
  exact recorded_erases (.pure ()) (fun _ m B ↦ publishSign_erases π p P T R us y f hi m B)
    (fun _ g ↦ tag_erases _ _ π U (uv g) _) _ _

variable (m : M)

noncomputable def programmedWin : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  (runtime1R X Z (frozen (material p P T) π y f) (∅, m)).evalDist₂ .instruments
    (realizeT (assign (V := Val) (assignment y f) T) (programmed π p P R us uv b))
    (SubState.basis ()) {x | x.2 = true ∧ fresh x.1}

include hi in
theorem graphRun_eq_programmed : graphRun () p (P,T) R π y f b =
    programmedWin π p P T R us uv b y f m := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  exact congrArg (fun μ : MeasureTheory.Measure (Output × Bool) ↦ μ {x | x.2 = true ∧ fresh x.1})
    ((programmed_erases π p P T R us uv b y f hi).law (∅, m) (SubState.basis ())).symm

/-- Retain the injectivity and public-target masks as multiplicative indicators.
There is no normalization, rejection sampling, or conditioning on the observed root. -/
theorem cleanWin_le_programmed (w : Word × Table) :
    letI := p.params
    cleanWin p b w ≤
    avg fun π : Equiv.Perm (X × Z) ↦ avg fun y : Round → X ↦ flag (¬ publicHit p w y) *
      avg fun f : JointKey ↦ flag (Function.Injective (capAt (material p w.1 w.2) π y f)) *
        avg fun R : Bases ↦ programmedWin π p w.1 w.2 R us uv b y f m := by
  let _ := p.params
  refine (cleanWin_le_cleanRun () p b w).trans (le_of_eq (avg_congr fun π ↦ avg_congr fun y ↦ ?_))
  refine congrArg (flag (¬ publicHit p w y) * ·) (avg_congr fun f ↦ ?_)
  by_cases hf : Function.Injective (capAt (material p w.1 w.2) π y f)
  · exact congrArg (flag _ * ·) (avg_congr fun R ↦ graphRun_eq_programmed π p w.1 w.2 R us uv b y f hf m)
  · rw [flag_false hf, zero_mul, zero_mul]

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
