module

public import Proof.Qrpm.Multi.Lens
public import Proof.Qrpm.Multi.Coordinates
public import Proof.Qrpm.Assembly.StagedGame

@[expose] public section

/-!
# One user's QRPM stage in the joint machine

User `i`'s lane (`lane i`) injects the scalar joint coordinates `Paths.Joint.Coord` into the
global coordinates `Coord n` along `tagAt i`: the structural rounds and the private words are
tagged by `i`, the two structural key functions are **shared**. The joint template signature
`Kitₙ n M` has one disclosed set of global coordinates and one inner memory per user; `Machineₙ`
is its realized signature.

* `vals_lane`: the user's values of a global world are its restriction `restrict w i`.
* `liftₙ i`: a local stage of user `i` in the joint machine; `realizeT_liftₙ`, `liftₙ_legal`,
  `liftₙ_bind`, `liftₙ_map`, `liftₙ_next`, `liftₙ_cost`, `liftₙ_erases`, `framed_liftₙ`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave
  _root_.leanSphincs.QuantumBridge _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly IPFunctor
open Stopped (Erases Answer framed)
open scoped Classical

variable [Params] {n : ℕ}

/-- The local reading of a global value at a coordinate of user `i`. -/
def laneGet (i : Fin n) : (s : Paths.Joint.Coord) → Field (tagAt i s) → GraphSigner.Field Val s
  | .inl (.inl _), a => a
  | .inl (.inr _), a => a
  | .inr _, a => a

/-- **User `i`'s lane**: tagged rounds and words, shared keys. -/
def lane (i : Fin n) : Lane n (GraphSigner.Field Val) (fun s : Coord n ↦ Field s) where
  user := i
  emb := ⟨tagAt i, tagAt_injective i⟩
  get := laneGet i

theorem lane_emb (i : Fin n) (s : Paths.Joint.Coord) : (lane i).emb s = tagAt i s := rfl

/-- **The user's values are its restriction.** -/
theorem vals_lane (w : World n) (i : Fin n) : (lane i).vals w = restrict w i := by
  funext s
  rcases s with (r | x) | c <;> rfl

theorem vals_lane_assign (T : Fin n → Private.Table) (y : Fin n → Paths.Round → X)
    (f : JointKey) (i : Fin n) :
    (lane i).vals (assign T y f) = GraphSigner.assign (V := Val) (assignment (y i) f) (T i) := by
  rw [vals_lane, restrict_assign]

/-- User `i`'s world is the scalar world of its table, its rounds and the shared keys. -/
theorem restrict_eq (w : World n) (i : Fin n) :
    restrict w i = GraphSigner.assign (V := Val) (assignment (ys w i) (fs w)) (table w i) :=
  (Joint.assign_world (restrict w i)).symm

variable (M : Type)

/-- The joint template signature: global coordinates, one inner memory per user. -/
abbrev Kitₙ (n : ℕ) := tmplSpec X Z (Coord n) (fun s : Coord n ↦ Field s) (Fin n → M) (fun _ ↦ True)

/-- The joint signature of realized programs. -/
abbrev Machineₙ (n : ℕ) := recHwSpec X Z (Coord n) (Fin n → M)

/-- The joint memory: the disclosed global coordinates and one inner memory per user. -/
abbrev Storeₙ (n : ℕ) := HwReg X Z (JMem n (Coord n) M)

variable {M} {B C : QReg} {α β : Type}

/-- **User `i`'s stage in the joint machine.** -/
noncomputable def liftₙ (i : Fin n) (x : QComp (Kit (GraphSigner.Field Val) M) B C α) :
    QComp (Kitₙ M n) B C α :=
  (lane i).liftT (fun _ _ ↦ trivial) x

/-- User `i`'s realized program in the joint machine. -/
noncomputable def liftRₙ (i : Fin n) (x : QComp (recHwSpec X Z Paths.Joint.Coord M) B C α) :
    QComp (Machineₙ M n) B C α :=
  (lane i).liftR x

theorem realizeT_liftₙ (w : World n) (i : Fin n) (x : QComp (Kit (GraphSigner.Field Val) M) B C α) :
    realizeT w (liftₙ i x) = liftRₙ i (realizeT (restrict w i) x) := by
  rw [← vals_lane]
  exact (lane i).realizeT_liftT _ w x

theorem liftₙ_legal [Fintype M] [DecidableEq M] (i : Fin n)
    {x : QComp (Kit (GraphSigner.Field Val) M) B B α} (h : GraphSigner.Legal x) :
    GraphSigner.Legal (liftₙ i x) :=
  Lane.Legal.liftT (lane i) _ h

theorem liftₙ_bind (i : Fin n) (x : QComp (Kit (GraphSigner.Field Val) M) B C α)
    (k : α → QComp (Kit (GraphSigner.Field Val) M) C C β) :
    liftₙ i (x.bind k) = QuantumComp₂.bind (liftₙ i x) fun a ↦ liftₙ i (k a) :=
  (lane i).liftT_bind₂ _ x k

theorem liftₙ_map (i : Fin n) (x : QComp (Kit (GraphSigner.Field Val) M) B C α) (f : α → β) :
    liftₙ i (QuantumComp₂.map f x) = QuantumComp₂.map f (liftₙ i x) :=
  (lane i).liftT_map _ x f

theorem liftRₙ_bind (i : Fin n) (x : QComp (recHwSpec X Z Paths.Joint.Coord M) B C α)
    (k : α → QComp (recHwSpec X Z Paths.Joint.Coord M) C C β) :
    liftRₙ i (QuantumComp₂.bind x k) = QuantumComp₂.bind (liftRₙ i x) fun a ↦ liftRₙ i (k a) :=
  (lane i).liftR_bind₂ x k

theorem liftₙ_next [Fintype M] [DecidableEq M] (i : Fin n)
    (f : GraphSigner.Fetch (GraphSigner.Field Val) α)
    (k : α → GraphSigner.Stage X Z (GraphSigner.Field Val) M (fun _ ↦ True) B β) :
    liftₙ i (f.next k) = ((lane i).fetch f).next fun a ↦ liftₙ i (k a) :=
  (lane i).liftT_next _ f k

/-- A fetch of user `i` at a global world reads the user's world. -/
theorem get_fetch_lane (i : Fin n) (f : GraphSigner.Fetch (GraphSigner.Field Val) α) (w : World n) :
    ((lane i).fetch f).get w = f.get (restrict w i) := by
  rw [Lane.get_fetch, vals_lane]

/-- **Charges of a lifted stage**: the global ledger read on the user's ports. -/
theorem liftₙ_cost (i : Fin n) (κ : (Machineₙ M n).Port → ℕ) (w : World n)
    {x : QComp (Kit (GraphSigner.Field Val) M) B C α} {b : ℕ}
    (h : IFreeM.IsChargeBound (realizeT (restrict w i) x)
      (portCharge fun j ↦ κ ((lane i).recPort j)) b) :
    IFreeM.IsChargeBound (realizeT w (liftₙ i x)) (portCharge κ) b := by
  rw [realizeT_liftₙ]
  exact (lane i).isChargeBound_liftR (fun _ ↦ rfl) h

/-- **Charges of a lifted realized program.** -/
theorem liftRₙ_cost (i : Fin n) (κ : (Machineₙ M n).Port → ℕ)
    {x : QComp (recHwSpec X Z Paths.Joint.Coord M) B C α} {b : ℕ}
    (h : IFreeM.IsChargeBound x (portCharge fun j ↦ κ ((lane i).recPort j)) b) :
    IFreeM.IsChargeBound (liftRₙ i x) (portCharge κ) b :=
  (lane i).isChargeBound_liftR (fun _ ↦ rfl) h

/-- **The memory/record erasure of a lifted stage** is that of the local stage. -/
theorem liftₙ_erases (i : Fin n) {L : Hw X Z} {w : World n}
    {x : QComp (Kit (GraphSigner.Field Val) M) B C α} {y : QComp (hwReadSpec X Z Unit) B C α}
    (h : Erases L (restrict w i) x y) : Erases L w (liftₙ i x) y := by
  rw [← vals_lane] at h
  exact Lane.Erases.liftT (lane i) _ h

/-- A framed request of a lifted signer is the lifted framed request. -/
theorem framed_liftₙ (i : Fin n) (sg : Answer (Kit (GraphSigner.Field Val) M)) (m : Req) {A : QReg}
    (F : QReg) (e : A ≃ U × F) :
    framed (fun m B ↦ liftₙ i (sg m B)) m F e = liftₙ i (framed sg m F e) :=
  (lane i).framed_liftT _ sg m F e

end leanSphincs.QuantumGame.Multi.Qrpm
