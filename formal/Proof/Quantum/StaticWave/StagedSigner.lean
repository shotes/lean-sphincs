module

public import Proof.Quantum.StaticWave.Stage

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Stopped Qrpm.Core Security Security.GraphView Security.Graph Security.PrunedGraph
  Concrete Completeness _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly

variable [Params] {S : Type} {D : S → Type}

abbrev Cell := Base × HashOutput
abbrev Found := Layer → Counter × Encoding

def ix (a : Cell) : Index := digestIndex (truncateMessageDigest fun _ ↦ a.2)
def chosen (a : Cell) : FTree → FLeaf := digestLeaves (truncateMessageDigest fun _ ↦ a.2)

def assemble (d : PublicData) (t : HiddenGraph.Table) (a : Cell) (f : Found) : Signature :=
  ⟨toRand a.1, assembledFors d t (ix a) (chosen a),
    layerSignatures d (ix a) f (assembledValues t (ix a) f)⟩

/-- Fetch the root before the scan; inspect the key messages only after landing;
reveal leaf secrets and chain values only after *every* layer has succeeded. -/
structure Plan {S : Type} (D : S → Type) where
  initial : Fetch D PublicData
  messages : Index → Fetch D PublicData
  opening : Cell → Found → Fetch D Signature

variable (p : Plan D) (P : PublicParameter)

noncomputable def trials (d : PublicData) (a : Cell) (w : ℕ) :=
  sequenceFin fun l ↦ tryWord P d (ix a) l w 0

structure Implements (v : (s : S) → D s) (d : PublicData) (t : HiddenGraph.Table) : Prop where
  root : (p.initial.get v).root = d.root
  words : ∀ a w, trials P ((p.messages (ix a)).get v) a w = trials P d a w
  signature : ∀ a f, (p.opening a f).get v = assemble d t a f

theorem search_root {d d' : PublicData} (h : d.root = d'.root) (m : Message) (bs : List Base) :
    search P d m bs = search P d' m bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have he : digestInput P d m b = digestInput P d' m b :=
      Subtype.ext (congrArg (fun r ↦ digestAddr P r m b) h)
    rw [search, search, he, ih]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M] {B : QReg} {β : Type}
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s} {L : Hw X Z}
  (port : Input → Stage X Z D M good B HashOutput) (send : Option Signature → β)

noncomputable def openChosen (a : Cell) (answers : Layer → Option (Counter × Encoding)) :
    Stage X Z D M good B β :=
  match allSome answers with
  | none => QuantumComp₂.pure (send none)
  | some f => (p.opening a f).next fun σ ↦ QuantumComp₂.pure (send (some σ))

noncomputable def onHit (w : ℕ) (a : Cell) : Stage X Z D M good B β :=
  (p.messages (ix a)).next fun d ↦ runStage port (openChosen p send a) (trials P d a w)

noncomputable def afterScan (w : ℕ) (tr : List Cell) : Stage X Z D M good B β :=
  match accepted digestLands tr with
  | none => QuantumComp₂.pure (send none)
  | some a => onHit p P port send w a

noncomputable def staged (w n : ℕ) (b : Base) (m : Message) : Stage X Z D M good B β :=
  p.initial.next fun d ↦ runStage port (afterScan p P port send w)
    (search P d m (window id b n))

variable {port}

theorem staged_legal (hp : ∀ x, Legal (port x)) (w n : ℕ) (b : Base) (m : Message) :
    Legal (staged p P port send w n b m) := by
  refine p.initial.legal fun d ↦ legal_run hp (fun tr ↦ ?_) _
  unfold afterScan
  split
  · exact legal_pure _
  · refine Fetch.legal _ fun _ ↦ legal_run hp (fun answers ↦ ?_) _
    unfold openChosen
    split
    · exact legal_pure _
    · exact Fetch.legal _ fun _ ↦ legal_pure _

variable {d : PublicData} {t : HiddenGraph.Table}
  {plain : Input → QComp (hwReadSpec X Z Unit) B B HashOutput}

theorem erases_onHit (hv : Implements p P v d t)
    (hp : ∀ x, Erases L v (port x) (plain x)) (w : ℕ) (a : Cell) :
    Erases L v (onHit p P port send w a) (compile plain (send <$> atLanded P d t w a)) := by
  refine Fetch.erases _ ?_
  rw [hv.words]
  change Erases _ _ _ (compile plain (send <$> ((fun answers ↦
    (allSome answers).map (assemble d t a)) <$> trials P d a w)))
  rw [Functor.map_map]
  refine erases_run (k' := fun answers ↦ Prog.pure (send ((allSome answers).map (assemble d t a))))
    hp (fun answers ↦ ?_) _
  unfold openChosen
  cases h : allSome answers with
  | none => exact Erases.pure _
  | some f =>
    refine Fetch.erases _ ?_
    rw [hv.signature]
    exact Erases.pure _

/-- Both cutoff profiles, including the complete rejected prefix and all failure branches. -/
theorem staged_erases (hv : Implements p P v d t)
    (hp : ∀ x, Erases L v (port x) (plain x)) (w n : ℕ) (b : Base) (m : Message) :
    Erases L v (staged p P port send w n b m) (compile plain (send <$> graphCalls P d t w n b m)) := by
  refine Fetch.erases _ ?_
  rw [search_root P hv.root, graphCalls, map_bind]
  refine erases_run hp (fun tr ↦ ?_) _
  unfold afterScan
  cases accepted digestLands tr with
  | none => exact Erases.pure _
  | some a => exact erases_onHit p P send hv hp w a

end leanSphincs.QuantumGame.StaticWave.GraphSigner
