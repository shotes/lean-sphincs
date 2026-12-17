module

public import Proof.Quantum.StaticWave.Support

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Support

open IPFunctor Stopped GraphSigner Qrpm.Core Security Security.GraphView _root_.Quantum
  _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M] {D : S → Type}
  {good : LazyProg X Z S D → Prop} {v : (s : S) → D s}
  {A B C : QReg} {α β : Type} {I Q R : Book X Z S → Prop} {d : Book X Z S}

theorem seq {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} (h : Safe I Q (realizeT v x) d)
    (hk : ∀ a e, Q e → Safe I R (realizeT v (k a)) e) : Safe I R (realizeT v (x.bind k)) d := by
  rw [realizeT_bind₂]
  exact h.bind₂ hk

theorem fetch (f : Fetch D α) {k : α → QComp (tmplSpec X Z S D M good) B B β}
    (h : Safe I Q (realizeT v (k (f.get v))) (d.1, d.2 ∪ f.need)) :
    Safe I Q (realizeT v (f.next k)) d := ⟨trivial, fun _ _ ↦ h⟩

theorem lifted (x : QComp (hwReadSpec X Z M) A B α) (hI : I d) (hQ : Q d) :
    Safe I Q (realizeT v (readLiftQ good x)) d := by
  induction x using QuantumComp₂.inductionOn with
  | pure => exact hQ
  | primBind _ _ o k ih => exact fun r ↦ ih r.down
  | queryBind _ _ i E e k ih =>
    cases i with
    | inl => exact ⟨hI, fun r ↦ ih r.down⟩
    | inr c =>
      cases c <;> exact ⟨⟨hI, fun _ _ ↦ rfl⟩, fun r ↦ ih (r.down.1, r.down.2.2)⟩

variable {J : Type} (ports : J → SpongePort) {sg : Answer (tmplSpec X Z S D M good)}

theorem compiled (hs : ∀ m E e, Q e → Safe I Q (realizeT v (sg m E)) e)
    (hq : ∀ e, Q e → I e) (x : QComp (spec (wires ports X Z)) A B α) (h : Q d) :
    Safe I Q (realizeT v (template ports sg x)) d := by
  induction x using QuantumComp₂.inductionOn generalizing d with
  | pure => exact h
  | primBind _ _ o k ih => exact fun r ↦ ih r.down h
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact ⟨hq d h, fun r ↦ ih r.down h⟩
    | sign m =>
      change Safe I Q (realizeT v ((framed sg m E e).bind fun r ↦ template ports sg (k r))) d
      refine seq (Q := Q) ?_ fun r _ hr ↦ ih r hr
      exact seq (hs m A d h) fun _ _ he _ ↦ he

variable {port : Input → Stage X Z D M good B HashOutput}

theorem run {k : α → Stage X Z D M good B β}
    (hp : ∀ q e, Q e → Safe I Q (realizeT v (port q)) e)
    (hk : ∀ a e, Q e → Safe I R (realizeT v (k a)) e) (x : Calls α) (h : Q d) :
    Safe I R (realizeT v (runStage port k x)) d := by
  induction x generalizing d with
  | pure => exact hk _ d h
  | call q k ih => exact seq (hp q d h) fun a _ ha ↦ ih a ha

variable [Params] (p : Plan D) (P : PublicParameter) (send : Option Signature → β)
  {release : Cell → Found → Install X Z D M good B}

theorem publishing_safe (w n : ℕ) (b : Base) (m : Message)
    (h₀ : ∀ e, Q e → Q (e.1, e.2 ∪ p.initial.need))
    (hm : ∀ i e, Q e → Q (e.1, e.2 ∪ (p.messages i).need))
    (hp : ∀ q e, Q e → Safe I Q (realizeT v (port q)) e)
    (hr : ∀ a f e, Q e → Safe I (fun d ↦ Q (d.1, d.2 ∪ (p.opening a f).need))
      (realizeT v (release a f)) e) (h : Q d) :
    Safe I Q (realizeT v (publishing p P port send release w n b m)) d := by
  refine fetch _ (run hp (fun tr e he ↦ ?_) _ (h₀ d h))
  split
  · exact he
  · refine fetch _ (run hp (fun answers e' he' ↦ ?_) _ (hm _ e he))
    split
    · exact he'
    · exact seq (hr _ _ e' he') fun _ _ hn ↦ fetch _ hn

end leanSphincs.QuantumGame.StaticWave.Support
