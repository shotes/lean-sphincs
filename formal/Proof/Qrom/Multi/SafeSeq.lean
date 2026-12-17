module

public import Proof.Qrom.Multi.SafeLift
public import Proof.Quantum.Multi.Lift
public import Proof.Quantum.StaticWave.SupportRules

@[expose] public section

/-!
# Safe stages with return values

`Support.Safe` reads only the classical book at a leaf, not the returned value. A stage whose
continuation is safe only for the values it actually returns (a setup returning the tables
it has installed) is tracked by `Yields P x`: every leaf of `x` returns a value in `P`.

* `Safe.bind_yields`: a safe stage yielding values in `P`, followed by a continuation safe at
  every value in `P`.
* `Yields.liftR`, `yields_next`, `yields_bind`: yields pass through the user lift, fetches and
  sequencing.
* `safe_seqUsers`: the stages of all users in order, with an invariant indexed by the number of
  users done; the results are collected pointwise.
* `safe_template`: the tagged template is safe when every user's signer is.
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open IPFunctor Stopped StaticWave GraphSigner _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly StaticWave.Support

universe u v

section yields

variable {L : LocalSig.{u, v}} {s : QuantumOracleSpec.{0, 0}} {B : QReg} {α : Type}

/-- **Every leaf of the program returns a value in `P`.** -/
def Yields (P : α → Prop) : {A : QReg} → QuantumComp L s (QuantumComp₂.Leaf B α) A → Prop
  | _, .pure a => P a.2
  | _, .liftBind _ k => ∀ b, Yields P (k b)

theorem yields_pure {A : QReg} {P : α → Prop} {a : α} (h : P a) :
    Yields P (QuantumComp₂.pure (L := L) (spec := s) (A := A) a) := h

theorem yields_bind {A C : QReg} {β : Type} {P : α → Prop} {R : β → Prop}
    {x : QuantumComp₂ L s A B α} {k : α → QuantumComp₂ L s B C β} (hx : Yields P x)
    (hk : ∀ a, P a → Yields R (k a)) : Yields R (x.bind k) := by
  induction x using QuantumComp₂.inductionOn with
  | pure _ a => exact hk a hx
  | primBind _ _ o k' ih => exact fun b ↦ ih b.down (hx b) hk
  | queryBind _ _ i E ℓ k' ih => exact fun b ↦ ih b.down (hx b) hk

end yields

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {M : Type} {A B C : QReg} {α β : Type}

theorem Yields.liftR {n : ℕ} (u : Fin n) {P : α → Prop}
    {x : QComp (recHwSpec X Z S M) A B α} (h : Yields P x) : Yields P (Multi.liftR u x) := by
  induction x using IFreeM.inductionOn with
  | pure _ _ => exact h
  | liftBind _ c k ih =>
    rcases c with o | ⟨((i | c) | c) | T, E, ℓ⟩
    · exact fun b ↦ ih _ (h _)
    · exact fun b ↦ ih _ (h _)
    · cases c <;> exact fun b ↦ ih _ (h _)
    · exact fun b ↦ ih _ (h _)
    · exact fun b ↦ ih _ (h _)

variable {I Q R : Book X Z S → Prop} {d : Book X Z S}

/-- **Sequencing at the yielded values.** -/
theorem Safe.bind_yields {P : α → Prop} {x : QComp (recHwSpec X Z S M) A B α}
    {k : α → QComp (recHwSpec X Z S M) B C β} (h : Safe I Q x d) (hy : Yields P x)
    (hk : ∀ a, P a → ∀ e, Q e → Safe I R (k a) e) : Safe I R (x.bind k) d := by
  induction x using QuantumComp₂.inductionOn generalizing d with
  | pure _ a => exact hk a hy d h
  | primBind _ _ o k' ih => exact fun b ↦ ih b.down (h b) (hy b) hk
  | queryBind _ _ i E ℓ k' ih => exact ⟨h.1, fun b ↦ ih b.down (h.2 b) (hy b) hk⟩

variable [Fintype M] [DecidableEq M] {D : S → Type} {good : LazyProg X Z S D → Prop}
  {v : (s : S) → D s}

theorem yields_next {P : β → Prop} (f : Fetch D α)
    {k : α → QComp (tmplSpec X Z S D M good) B B β} (h : Yields P (realizeT v (k (f.get v)))) :
    Yields P (realizeT v (f.next k)) := fun _ _ ↦ h

theorem yields_realizeT_bind {P : α → Prop} {R : β → Prop} {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} (hx : Yields P (realizeT v x))
    (hk : ∀ a, P a → Yields R (realizeT v (k a))) : Yields R (realizeT v (x.bind k)) := by
  rw [realizeT_bind₂]
  exact yields_bind hx hk

theorem yields_unit {x : QComp (recHwSpec X Z S M) A B Unit} : Yields (fun _ ↦ True) x := by
  induction x using QuantumComp₂.inductionOn with
  | pure => trivial
  | primBind _ _ o k ih => exact fun b ↦ ih b.down
  | queryBind _ _ i E ℓ k ih => exact fun b ↦ ih b.down

/-- The stages of all users yield their values pointwise. -/
theorem yields_seqUsers : ∀ {n : ℕ} {f : Fin n → QComp (tmplSpec X Z S D M good) B B α}
    {P : Fin n → α → Prop}, (∀ u, Yields (P u) (realizeT v (f u))) →
    Yields (fun r ↦ ∀ u, P u (r u)) (realizeT v (Multi.seqUsers n f))
  | 0, _, _, _ => fun u ↦ u.elim0
  | n + 1, f, P, hf => by
    rw [Multi.seqUsers]
    refine yields_realizeT_bind (hf 0) fun a ha ↦ yields_realizeT_bind
      (yields_seqUsers (f := fun u ↦ f u.succ) (P := fun u ↦ P u.succ) fun u ↦ hf u.succ)
      fun r hr ↦ yields_pure (Fin.cases ha hr)

/-- **The stages of all users in order.** The invariant `J k` holds once the first `k` users
are done. -/
theorem safe_seqUsers : ∀ {n : ℕ} {f : Fin n → QComp (tmplSpec X Z S D M good) B B α}
    {J : ℕ → Book X Z S → Prop},
    (∀ u e, J u.val e → Safe I (J (u.val + 1)) (realizeT v (f u)) e) →
    ∀ {d}, J 0 d → Safe I (J n) (realizeT v (Multi.seqUsers n f)) d
  | 0, _, _, _, _, hd => hd
  | n + 1, f, J, hf, d, hd => by
    rw [Multi.seqUsers]
    refine seq (hf 0 d hd) fun a e he ↦ seq (safe_seqUsers (f := fun u ↦ f u.succ)
      (J := fun k ↦ J (k + 1)) (fun u e he ↦ hf u.succ e he) he) fun r e' he' ↦ he'

variable {J : Type} (ports : J → SpongePort) {n : ℕ}
  {sg : Fin n → Answer (tmplSpec X Z S D M good)}

/-- **The tagged template is safe** when the signer of every user is, from the postcondition,
and the postcondition implies the invariant at the direct calls. -/
theorem safe_template (hs : ∀ u m E e, Q e → Safe I Q (realizeT v (sg u m E)) e)
    (hq : ∀ e, Q e → I e) (x : QComp (taggedSpec n (wires ports X Z)) A B α) (h : Q d) :
    Safe I Q (realizeT v (Keyed.template ports sg x)) d := by
  induction x using QuantumComp₂.inductionOn generalizing d with
  | pure => exact h
  | primBind _ _ o k ih => exact fun r ↦ ih r.down h
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact ⟨hq d h, fun r ↦ ih r.down h⟩
    | sign u m =>
      change Safe I Q (realizeT v ((framed (sg u) m E e).bind fun r ↦
        Keyed.template ports sg (k r))) d
      refine seq (Q := Q) ?_ fun r _ hr ↦ ih r hr
      exact seq (hs u m A d h) fun _ _ he _ ↦ he

end leanSphincs.QuantumGame.Multi.Shared

end
