module

public import Proof.Quantum.StaticWave.Pass

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private MeasureTheory _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)

noncomputable def play (a : Bases) (x : QComp (spec (wires ports X Z)) A B α) :=
  R.run₂ .instruments (QuantumComp₂.bind (realizeT v (template ports (fun m ↦ sg (a m) m) x)) suffix)

noncomputable def request (m : Req) (E : QReg) (e : A ≃ U × E) (w : Word) :=
  R.run₂ .instruments (realizeT v (framed (sg w) m E e))

variable [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))

/-- Only the first request for a particular message makes a projection. All requests,
including repeats and failed searches, run the entire actual signer on the post-state. -/
noncomputable def pruned : {A : QReg} → IFreeM (SignTree (spec (wires ports X Z)))
    (QuantumComp₂.Leaf B α) A → Memo → SubState (A × R.D) → ℝ≥0∞
  | _, .pure ⟨rfl, a⟩, _, ρ => (R.run₂ .instruments (suffix a)).outcomeMeasure ρ W
  | _, .liftBind (.prim o) k, t, ρ => ∑' b, pruned (k (ULift.up b)) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | _, .liftBind (.query (.direct i) E e) k, t, ρ => ∑' r, pruned (k (ULift.up r)) t
      ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)
  | A, .liftBind (.query (.sign m) E e) k, t, ρ =>
    match t m with
    | some w => ∑' r, pruned (k (ULift.up r)) t ((request R v sg m E e w).post ρ r)
    | none => avg fun w ↦ ∑' r, pruned (k (ULift.up r)) (Function.update t m (some w))
        ((request R v sg m E e w).post (retain (G A m w) ρ) r)

variable (hW : MeasurableSet W) (a : Bases)
include hW

theorem play_prim (o : LocalSig.instruments.{0}.Op A)
    (k : (b : LocalSig.instruments.Outcome o) →
      QComp (spec (wires ports X Z)) (LocalSig.instruments.next o b) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.primBind o k)).outcomeMeasure ρ W =
      ∑' b, (play ports R v sg suffix a (k b)).outcomeMeasure
        (((LocalSig.Interp.instruments o).frame R.D).post ρ b) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.primBind o fun b ↦
    QuantumComp₂.bind (realizeT v (template ports (fun m ↦ sg (a m) m) (k b))) suffix)).outcomeMeasure ρ W = _
  rw [run₂_primBind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hW]

theorem play_query (i : I) (E : QReg) (e : A ≃ wires ports X Z i × E)
    (k : Unit → QComp (spec (wires ports X Z)) (QReg.of (wires ports X Z i × E)) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.queryBind (.direct i) E e k)).outcomeMeasure ρ W =
      ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.queryBind (.inl (.inl (.inl (ports i)))) E e fun r ↦
    QuantumComp₂.bind (realizeT v (template ports (fun m ↦ sg (a m) m) (k r))) suffix)).outcomeMeasure ρ W = _
  erw [run₂_queryBind, DSubInstrument.outcomeMeasure_bind, Measure.sum_apply _ hW]
  rfl

theorem play_sign (m : Req) (E : QReg) (e : A ≃ U × E)
    (k : Resp → QComp (spec (wires ports X Z)) (QReg.of (U × E)) B α)
    (ρ : SubState (A × R.D)) :
    (play ports R v sg suffix a (QuantumComp₂.queryBind (.sign m) E e k)).outcomeMeasure ρ W =
      ∑' r, (play ports R v sg suffix a (k r)).outcomeMeasure
        ((request R v sg m E e (a m)).post ρ r) W := by
  unfold play
  change (R.run₂ .instruments (QuantumComp₂.bind (realizeT v ((framed (sg (a m)) m E e).bind fun r ↦
    template ports (fun m ↦ sg (a m) m) (k r))) suffix)).outcomeMeasure ρ W = _
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc, run₂_bind, DSubInstrument.outcomeMeasure_bind,
    Measure.sum_apply _ hW]
  rfl

end leanSphincs.QuantumGame.StaticWave.Cut
