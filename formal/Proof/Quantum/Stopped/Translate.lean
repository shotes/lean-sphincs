module

public import Proof.Quantum.Stopped.Publish
public import Proof.Quantum.Hybrid.Mismatch
public import Proof.Quantum.Games.Direct

@[expose] public section

namespace leanSphincs.QuantumGame.Stopped

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly IPFunctor

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B : QReg} {α : Type}
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s} {L : Hw X Z}

theorem Erases.act (p : SubInstrument A B α) :
    Erases L v (QComp.act p : QComp (tmplSpec X Z S D M good) A B α) (QComp.act p) :=
  ⟨QComp.act p, DropRec.prim (Ω := QuantumComp₂.Leaf B α)
    (o := (⟨α, fun _ ↦ B, p⟩ : LocalSig.instruments.{0}.Op A)) (fun r ↦ .pure ⟨rfl, r⟩),
    DropsTo.prim (Ω := QuantumComp₂.Leaf B α)
      (o := (⟨α, fun _ ↦ B, p⟩ : LocalSig.instruments.{0}.Op A))
      (fun r ↦ DropsTo.pure (Ω := QuantumComp₂.Leaf B α) (A := B) ⟨rfl, r⟩)⟩

abbrev Answer (s : QuantumOracleSpec.{0,0}) := Req → ∀ B : QReg, QComp s B B Resp

/-- Frame a request beside the actual workspace. No flattening or measurement of that
workspace; the result is the byte response, including `none`. -/
noncomputable def framed {s : QuantumOracleSpec.{0,0}} (sg : Answer s) (m : Req)
    (E : QReg) (ℓ : A ≃ U × E) : QComp s A (QReg.of (U × E)) Resp :=
  (sg m A).bind fun r ↦
    (QComp.act (A := A) (B := QReg.of (U × E)) (SubInstrument.relabel ℓ)).bind fun _ ↦
      QuantumComp₂.pure r

variable {I : Type} (ports : I → SpongePort)

abbrev wires (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] :=
  fun i ↦ spongeIn X Z (ports i)

/-- QROM takes `ports = fun _ ↦ .h`; the compiled QRPM interface takes `ports = id`. -/
noncomputable def template (sg : Answer (tmplSpec X Z S D M good)) :
    {A : QReg} → IFreeM (SignTree (spec (wires ports X Z))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (tmplSpec X Z S D M good)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ template sg (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inl (.inl (.inl (ports i)))) E e) fun r ↦ template sg (k r)
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (framed sg m E e) fun r ↦ template sg (k (ULift.up r))

noncomputable def erased (sg : Answer (hwReadSpec X Z Unit)) :
    {A : QReg} → IFreeM (SignTree (spec (wires ports X Z))) (QuantumComp₂.Leaf B α) A →
      IFreeM (SignTree (hwReadSpec X Z Unit)) (QuantumComp₂.Leaf B α) A
  | _, .pure x => .pure x
  | _, .liftBind (.prim o) k => .liftBind (.prim o) fun r ↦ erased sg (k r)
  | _, .liftBind (.query (.direct i) E e) k =>
    .liftBind (.query (.inl (ports i)) E e) fun r ↦ erased sg (k r)
  | _, .liftBind (.query (.sign m) E e) k =>
    QuantumComp₂.bind (framed sg m E e) fun r ↦ erased sg (k (ULift.up r))

variable {sg : Answer (tmplSpec X Z S D M good)} {sy : Answer (hwReadSpec X Z Unit)}

theorem erases_template (hs : ∀ m A, Erases L v (sg m A) (sy m A))
    (x : QComp (spec (wires ports X Z)) A B α) :
    Erases L v (template ports sg x) (erased ports sy x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a => exact Erases.pure a
  | primBind A B o k ih =>
    choose z hr hp using ih
    exact ⟨QuantumComp₂.primBind o z, DropRec.prim o hr, DropsTo.prim o hp⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      choose z hr hp using ih
      exact ⟨QuantumComp₂.queryBind (.inl (.inl (ports i))) E e z,
        DropRec.sponge (ports i) E e hr, DropsTo.query (.inl (ports i)) E e hp⟩
    | sign m =>
      change Erases L v ((framed sg m E e).bind fun r ↦ template ports sg (k r))
        ((framed sy m E e).bind fun r ↦ erased ports sy (k r))
      refine Erases.bind ?_ ih
      exact (hs m A).bind fun r ↦ (Erases.act _).bind fun _ ↦ Erases.pure r

theorem disc_template [DecidableEq S] (hs : ∀ m A, Disc (sg m A) ∅)
    (x : QComp (spec (wires ports X Z)) A B α) : Disc (template ports sg x) ∅ := by
  induction x using QuantumComp₂.inductionOn with
  | pure => trivial
  | primBind A B o k ih => exact ⟨Finset.empty_subset _, fun r ↦ disc_mono _ Finset.subset_union_left (ih r.down)⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact ⟨Finset.empty_subset _, fun r ↦ disc_mono _ Finset.subset_union_left (ih r.down)⟩
    | sign m =>
      change Disc ((framed sg m E e).bind fun r ↦ template ports sg (k r)) ∅
      refine disc₂_bind _ _ ?_ fun r _ h ↦ disc_mono _ h (ih r)
      exact disc₂_bind _ _ (hs m A) fun r T _ ↦ disc₂_bind _ _ (disc_act _ T) fun _ _ _ ↦ trivial

theorem keeps_template (hs : ∀ m A, KeepsLab (sg m A))
    (x : QComp (spec (wires ports X Z)) A B α) : KeepsLab (template ports sg x) := by
  induction x using QuantumComp₂.inductionOn with
  | pure => trivial
  | primBind A B o k ih => exact ⟨trivial, fun r ↦ ih r.down⟩
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact ⟨trivial, fun r ↦ ih r.down⟩
    | sign m =>
      change KeepsLab ((framed sg m E e).bind fun r ↦ template ports sg (k r))
      refine keepsLab₂_bind _ _ ?_ ih
      exact keepsLab₂_bind _ _ (hs m A) fun _ ↦ keepsLab₂_bind _ _ (keepsLab_act _) fun _ ↦ trivial

end leanSphincs.QuantumGame.Stopped
