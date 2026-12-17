module

public import Proof.Qrpm.Assembly.Adaptive
public import Proof.Qrpm.Assembly.JointPath
public import Proof.Quantum.StaticWave.Install
public import Proof.Quantum.StaticWave.Issued

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Security.PrunedGraph Concrete _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (B : QReg)
  (y : @Round p.params → X) (f : JointKey)

noncomputable def reader : @Reader p.params _ (@Values p.params) :=
  letI := p.params
  secretReader (Qrom.Assembly.Chunks.shakeBytes_profile p)
    (label (Qrom.Graph.surT (Wots.shakeTable P T) Wots.privSeed))

noncomputable def emit (s : @Position p.params) : QComp (Kit (@Values p.params) M) B B Unit :=
  letI := p.params
  ((reader p P T).payload (material p P T).P s).next fun x ↦
    Joint.openThrough π s (blocks x) (nBlk s - 1) (by have := nBlk_pos s; omega)
      fun _ ↦ QuantumComp₂.pure ()

section batches
variable [Params]

/-- Frozen rows include pruned chains. A positive step on one of these chains takes
a public override, not a hidden predecessor. Step zero still takes a private word. -/
noncomputable def pathRows (g : Batch) : List Position :=
  (Finset.univ.filter fun s ↦ issued g s ∨
    (g = none ∧ ¬ active s ∧ ¬ Qrom.Graph.keyed s)).toList

theorem mem_pathRows {g : Batch} {s : Position} :
    s ∈ pathRows g ↔ issued g s ∨ (g = none ∧ ¬ active s ∧ ¬ Qrom.Graph.keyed s) := by
  simp [pathRows]

theorem hidden_single_block {s : Position} (h : s ∉ pathRows none) : nBlk s = 1 := by
  have hn := (not_or.mp (mt mem_pathRows.mpr h)).1
  cases s with
  | chain => exact nBlk_chain ..
  | fleaf => exact nBlk_fleaf ..
  | _ => exact (hn trivial).elim

/-- Every remaining input is keyed or has one retained predecessor. For the latter
case, exposing its coordinate would already have installed this row. -/
theorem hidden_source {bs : List Batch} (hb : none ∈ bs) {s : Position}
    (h : ∀ g ∈ bs, s ∉ pathRows g) :
    Qrom.Graph.keyed s ∨ ∃ c, s.children = [c] ∧ active c ∧ ∀ g ∈ bs, ¬exposed g c := by
  obtain ⟨hi,ho⟩ := not_or.mp (mt mem_pathRows.mpr (h none hb))
  cases s with
  | fleaf => exact .inl trivial
  | chain l t a i j =>
    by_cases hj : j.val = 0
    · exact .inl hj
    have hp : 0 < j.val := Nat.pos_of_ne_zero hj
    have ha : active (.chain l t a i j) := by
      by_contra hn
      exact ho ⟨rfl,hn,hj⟩
    refine .inr ⟨.chain l t a i ⟨j.val - 1, by omega⟩, ?_, ha, ?_⟩
    · simp [Position.children, hp]
    · exact fun g hg he ↦ h g hg (mem_pathRows.mpr
        (.inl ((exposed_prev_iff g l t a i j hp).mp he)))
  | _ => exact (hi trivial).elim

end batches

noncomputable def install (g : @Batch p.params) : QComp (Kit (@Values p.params) M) B B Unit :=
  letI := p.params
  batch (emit π p P T B) (pathRows g)

theorem emit_legal (s : @Position p.params) : Legal (emit (M := M) π p P T B s) := by
  let _ := p.params
  refine Fetch.legal _ fun x ↦ ?_
  exact ⟨Joint.openThrough_disc _ _ _ _ _ _ fun _ ↦ trivial,
    Joint.openThrough_keeps _ _ _ _ _ _ fun _ ↦ trivial⟩

theorem install_legal (g : @Batch p.params) : Legal (install (M := M) π p P T B g) := by
  let _ := p.params
  exact batch_legal fun _ _ ↦ emit_legal ..

theorem payload_eq (s : @Position p.params) :
    letI := p.params
    blocks (((reader p P T).payload (material p P T).P s).get
      (assign (V := Val) (assignment y f) T)) = bl (material p P T) y s := by
  let _ := p.params
  let r := reader p P T
  let v := assign (V := Val) (assignment y f) T
  have hy : r.labels v = lab (material p P T) y := funext (label_get p P T y f)
  have ho : r.starts v = (material p P T).ots :=
    funext fun l ↦ funext fun u ↦ funext fun a ↦ funext fun i ↦
      (Qrom.Assembly.Chunks.otsT_eq P T (Qrom.Assembly.Chunks.shakeBytes_profile p)
        Wots.privSeed l u a i).symm
  have hf : r.secrets v = (material p P T).fts :=
    funext fun i ↦ funext fun κ ↦ funext fun j ↦
      (Qrom.Assembly.Chunks.ftsT_eq P T (Qrom.Assembly.Chunks.shakeBytes_profile p)
        Wots.privSeed i κ j).symm
  rw [Reader.payload_eq, hy, ho, hf]
  rfl

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))
include hi in
theorem emit_erases (s : @Position p.params) :
    letI := p.params
    Erases (frozen (material p P T) π y f) (assign (V := Val) (assignment y f) T)
      (emit (M := M) π p P T B s) (QuantumComp₂.pure ()) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  rw [payload_eq]
  exact Joint.openPath_erases π (material p P T) y f T s hi (fun _ ↦ QuantumComp₂.pure ())
    (Erases.pure ())

include hi in
theorem install_erases_rows (g : @Batch p.params) :
    letI := p.params
    Erases (frozen (material p P T) π y f) (assign (V := Val) (assignment y f) T)
      (install (M := M) π p P T B g) (QuantumComp₂.pure ()) := by
  let _ := p.params
  exact batch_erases fun s _ ↦ emit_erases π p P T B y f hi s

theorem install_congr {T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    install (M := M) π p P T' B = install π p P T B := by
  let _ := p.params
  have hp : (material p P T').P = (material p P T).P := par_congr p P T T'
  funext g
  unfold install emit reader
  rw [hp, surrogate_congr p P T h]

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
