module

public import Proof.Quantum.Stopped.TranslateCost
public import Proof.Qrpm.Assembly.CoreMain

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm.Core

open Stopped QuantumBridge Spec Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

variable {S : Type} {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {A B : QReg} {α : Type}

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s} {L : Hw X Z}

/-- Replace the implementation of each classical read, including arbitrary subroutines
whose later queries depend on earlier answers. -/
theorem compile_erases {Q Y : Type} {call : Q → QComp (hwReadSpec X Z M) A A Y}
    {base : Q → QComp (hwReadSpec X Z Unit) A A Y}
    (hc : ∀ x, ReadsRel good v (call x) (base x)) (p : Prog Q Y α) :
    ReadsRel good v (compile call p) (compile base p) := by
  induction p with
  | pure a => exact readsRel_pure v a
  | call q _ ih => exact (hc q).bind ih

theorem erased_eq (sg : Answer (hwReadSpec X Z Unit))
    (x : QComp (spec (spongeIn X Z)) A B α) : erased id sg x = readSigns sg x := by
  induction x using QuantumComp₂.inductionOn with
  | pure => rfl
  | primBind A B o k ih =>
    change QuantumComp₂.primBind o (fun r ↦ erased id sg (k r)) =
      QuantumComp₂.primBind o (fun r ↦ readSigns sg (k r))
    rw [funext ih]
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      change (QuantumComp₂.queryBind (.inl i) E e (fun r ↦ erased id sg (k r)) :
        QComp (hwReadSpec X Z Unit) A _ _) =
        (QuantumComp₂.queryBind (.inl i) E e (fun r ↦ readSigns sg (k r)) :
          QComp (hwReadSpec X Z Unit) A _ _)
      congr 1
      exact funext ih
    | sign m =>
      change QuantumComp₂.bind (signCallQ sg m E e) (fun r ↦ erased id sg (k r)) =
        QuantumComp₂.bind (signCallQ sg m E e) (fun r ↦ readSigns sg (k r))
      rw [funext ih]

noncomputable def recorded {K : Type} (key : QComp (tmplSpec X Z S D M good) U U K)
    (pk : K → PK) (sign : K → Answer (tmplSpec X Z S D M good))
    (verify : K → F → QComp (tmplSpec X Z S D M good) U U Bool) (b : Adversary (spongeIn X Z)) :
    QComp (tmplSpec X Z S D M good) U U (Output × Bool) :=
  key.bind fun k ↦ QuantumComp₂.bind (template id (sign k) (logged (b (pk k)))) fun o ↦
    (verify k o.1).map fun u ↦ (o, u)

theorem recorded_erases {K : Type} {key : QComp (tmplSpec X Z S D M good) U U K}
    {key' : QComp (hwReadSpec X Z Unit) U U K} {sign : K → Answer (tmplSpec X Z S D M good)}
    {sign' : K → Answer (hwReadSpec X Z Unit)}
    {verify : K → F → QComp (tmplSpec X Z S D M good) U U Bool}
    {verify' : K → F → QComp (hwReadSpec X Z Unit) U U Bool}
    (hk : Erases L v key key') (hs : ∀ k m B, Erases L v (sign k m B) (sign' k m B))
    (hf : ∀ k g, Erases L v (verify k g) (verify' k g)) (pk : K → PK) (b : Adversary (spongeIn X Z)) :
    Erases L v (recorded key pk sign verify b) (gameOf key' pk sign' verify' b) := by
  refine hk.bind fun k ↦ ?_
  have h := erases_template id (hs k) (logged (b (pk k)))
  rw [erased_eq] at h
  exact h.bind fun o ↦ (hf k o.1).map _

variable [AddCommGroup X] [AddCommGroup Z]

/-- A permutation call discloses its three classical answers in order. The update on the
final read can use the intermediate rate and the capacity at that read, but not future calls. -/
noncomputable def taggedPerm (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z)
    (u : X × Z → M → Option X → M) : QComp (hwReadSpec X Z M) B B (X × Z) :=
  (readCall (.readK s.1 keepR) B).bind fun a ↦
    let m := π (s.1, s.2 + a.1.getD 0)
    (readCall (.readK' m.1 keepR) B).bind fun b ↦
      let c := m.2 + b.1.getD 0
      (readCall (.readH c (u (m.1, c))) B).map fun h ↦ (m.1 + h.1.getD 0, c)

theorem taggedPerm_erases (v : (s : S) → D s) (π : Equiv.Perm (X × Z)) (B : QReg) (s : X × Z)
    (u : X × Z → M → Option X → M) :
    ReadsRel good v (taggedPerm π B s u) (permRead π B s) := by
  unfold taggedPerm permRead
  refine readsRel_readK_bind v _ _ _ fun a p ↦ readsRel_readK'_bind v _ _ _ fun b q ↦ ?_
  simp only [QuantumComp₂.map_eq_bind_pure]
  exact readsRel_readH_bind v _ _ _ fun _ _ ↦ readsRel_pure v _

end generic

variable {good : LazyProg X Z S D → Prop}

/-- The updated classical permutation reads of an actual Keccak program, including the
complete stopped trajectory and the final verifier. -/
noncomputable def tag (π : Equiv.Perm (X × Z)) (B : QReg)
    (u : Model.KeccakState → X × Z → M → Option X → M) (p : PermProg α) :
    QComp (tmplSpec X Z S D M good) B B α :=
  readLiftQ good (compile (fun x ↦ (taggedPerm π B (keccakStateEquiv x) (u x)).map keccakStateEquiv.symm) p)

theorem tag_erases (L : Hw X Z) (v : (s : S) → D s) (π : Equiv.Perm (X × Z)) (B : QReg)
    (u : Model.KeccakState → X × Z → M → Option X → M) (p : PermProg α) :
    Erases L v (tag (good := good) π B u p) (compile (keccakRead π B) p) :=
  Erases.read (compile_erases (fun x ↦ (taggedPerm_erases v π B _ (u x)).map keccakStateEquiv.symm) p)

end leanSphincs.QuantumGame.Qrpm.Core
