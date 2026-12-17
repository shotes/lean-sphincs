module

public import Proof.Quantum.StaticWave.GraphRequest
public import Proof.Quantum.Stopped.Translate

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.GraphSigner

open Stopped Qrpm.Core _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly

/-- A disclosure instruction names its inputs independently of their values. The next
instruction can depend on the result. -/
structure Fetch {S : Type} (D : S → Type) (α : Type) where
  need : Finset S
  decode : RevealVals D need → α

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {B : QReg} {α β : Type} {good : LazyProg X Z S D → Prop} {v : (s : S) → D s} {L : Hw X Z}

abbrev Stage (X Z : Type) [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {S : Type} (D : S → Type) (M : Type) (good : LazyProg X Z S D → Prop) (B : QReg) (α : Type) :=
  QComp (tmplSpec X Z S D M good) B B α

def Fetch.get (f : Fetch D α) (a : (s : S) → D s) := f.decode (restrictTo f.need a)

noncomputable def Fetch.next (f : Fetch D α) (k : α → Stage X Z D M good B β) :
    Stage X Z D M good B β := revealThen good f.need fun r ↦ k (f.decode r.1)

/-- The original game is recovered exactly in runtime 1; the same template has a
well-defined prefix view for the runtime-2 mass comparison. -/
structure Faithful (L : Hw X Z) (v : (s : S) → D s) (x : Stage X Z D M good B α)
    (y : QComp (hwReadSpec X Z Unit) B B α) : Prop where
  disc : Disc x ∅
  keeps : KeepsLab x
  erase : Erases L v x y

/-- Syntactic properties need to hold even for answer combinations that cannot occur on
this table. Exact erasure is needed only along the realized disclosure. -/
structure Legal (x : Stage X Z D M good B α) : Prop where
  disc : Disc x ∅
  keeps : KeepsLab x

theorem legal_pure (a : α) : Legal (QuantumComp₂.pure a : Stage X Z D M good B α) :=
  ⟨by trivial, by trivial⟩

theorem Legal.bind {x : Stage X Z D M good B α} {k : α → Stage X Z D M good B β}
    (hx : Legal x) (hk : ∀ a, Legal (k a)) : Legal (x.bind k) :=
  ⟨disc₂_bind x k hx.disc fun a _ h ↦ disc_mono _ h (hk a).disc,
    keepsLab₂_bind x k hx.keeps fun a ↦ (hk a).keeps⟩

theorem Fetch.legal (f : Fetch D α) {k : α → Stage X Z D M good B β} (hk : ∀ a, Legal (k a)) :
    Legal (f.next k) :=
  ⟨disc_revealThen _ _ _ fun r ↦ disc_mono _ (Finset.empty_subset _) (hk (f.decode r.1)).disc,
    keepsLab_revealThen _ _ fun r ↦ (hk (f.decode r.1)).keeps⟩

theorem Fetch.erases (f : Fetch D α) {k : α → Stage X Z D M good B β}
    {y : QComp (hwReadSpec X Z Unit) B B β} (h : Erases L v (k (f.get v)) y) :
    Erases L v (f.next k) y := Erases.reveal _ (fun r ↦ k (f.decode r)) h

/-- Execute a classical program, staging its individual calls rather than exposing a
function table. In particular this is not `compile` with a hidden value in its closure. -/
noncomputable def runStage (port : Input → Stage X Z D M good B HashOutput)
    (k : α → Stage X Z D M good B β) : Calls α → Stage X Z D M good B β
  | .pure a => k a
  | .call x r => (port x).bind fun y ↦ runStage port k (r y)

variable {port : Input → Stage X Z D M good B HashOutput}
  {basePort : Input → QComp (hwReadSpec X Z Unit) B B HashOutput}

theorem legal_run (hp : ∀ x, Legal (port x)) {k : α → Stage X Z D M good B β}
    (hk : ∀ a, Legal (k a)) (x : Calls α) : Legal (runStage port k x) := by
  induction x with
  | pure a => exact hk a
  | call q _ ih => exact (hp q).bind ih

theorem erases_run (hp : ∀ x, Erases L v (port x) (basePort x))
    {k : α → Stage X Z D M good B β} {k' : α → Calls β}
    (hk : ∀ a, Erases L v (k a) (compile basePort (k' a))) (x : Calls α) :
    Erases L v (runStage port k x) (compile basePort (x >>= k')) := by
  induction x with
  | pure a => exact hk a
  | call q _ ih => exact (hp q).bind ih

/-- A recorded classical read can update the auxiliary memory on every step. -/
theorem faithful_read {x : QComp (hwReadSpec X Z M) B B α}
    {y : QComp (hwReadSpec X Z Unit) B B α} (h : ReadsRel good v x y) :
    Faithful L v (readLiftQ good x) y := ⟨disc_readLift _ _, keepsLab_readLift _, .read h⟩

end leanSphincs.QuantumGame.StaticWave.GraphSigner
