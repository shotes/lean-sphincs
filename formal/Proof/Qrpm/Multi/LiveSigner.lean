module

public import Proof.Qrpm.Multi.LiveCredit
public import Proof.Qrpm.Multi.Install
public import Proof.Qrom.Multi.LiveSigner
public import Proof.Qrpm.Multi.StructuralPair
public import Proof.Qrpm.Multi.Forest
public import Proof.Qrpm.Parallel.ReadCost

@[expose] public section

/-!
# The lifted signers and setups on the global structural sets

The cut charges every physical port of the joint machine by `Scan.wCost` at the **global**
structural sets `gHwH, gHwK, gHwK'` (the union of the structural rows of all users, at the shared
`π` and keys): `G = 1024` per sponge and read port and per program off these sets, nothing on a
structural program of any user or on a record. A lifted stage of user `i` acts on the same physical
cells as the local stage (`wCost_recPort`, `fullCost_recPort`), and user `i`'s structural rows lie
in the global sets (`zeroOnPath_user`).

* `publish_live`, `issue_live`: a realized signature of user `i`, a repeat or a failed scan
  included, reads at most `3 (L + 3 J)` cells and installs only structural rows, so it costs at most
  `gSign p = 3 G (L + 3 J)`, in the joint machine as well.
* `setup_live`, `setupR_live`: the setup of user `i` is free, also lifted.
* `entry_zero`: after any setup free for the full charge at the exclusion sets, the global
  potential vanishes at every memo; `setupPrefix_live`, `entry_live`: the joint setup prefix of all
  users is free, so the global potential of the joint entry state vanishes.
-/

open Finset

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths Core
  _root_.leanSphincs.QuantumGame.Qrpm.Load
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning
open IPFunctor Spec Private QuantumBridge Stopped StaticWave StaticWave.GraphSigner
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid FullPrior
open Keyed (Memo Key load)
open Qrom.Assembly.PriorGrade (cellCost)
open scoped ENNReal Classical

/-! ## Charges of lifted ports -/

section lane

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {n : ℕ}
  {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type} {E : G → Type} {M : Type}
  (ι : Lane n D E) (Hh : Finset Z) (Hk Hk' : Finset X)

/-- A lifted port has the full charge of the local port: the same physical cell. -/
theorem fullCost_recPort (j : (recHwSpec X Z S M).Port) :
    fullCost Hh Hk Hk' (ι.recPort j) = fullCost Hh Hk Hk' j := by
  rcases j with ((j | c) | c) | T <;> rfl

/-- A lifted port has the weighted charge of the local port. -/
theorem wCost_recPort (c : ℕ) (j : (recHwSpec X Z S M).Port) :
    Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := G) (M := Fin n → M) c (ι.recPort j) =
      Parallel.Qrpm.Scan.wCost Hh Hk Hk' (S := S) (M := M) c j := by
  unfold Parallel.Qrpm.Scan.wCost
  rw [fullCost_recPort]

end lane

/-! ## The structural rows of every user lie in the global sets -/

section path

variable [Params] {n : ℕ} (M₀ : Fin n → Mat) (π : Equiv.Perm (X × Z)) (y : Fin n → Round → X)
  (f : JointKey) (M : Type)

/-- The full charge at the global structural sets of the shared keys `f`. -/
noncomputable abbrev gFull : (recHwSpec X Z Joint.Coord M).Port → ℕ :=
  fullCost (gHwH M₀ π (keys f).1 (keys f).2 y) (gHwK M₀ y) (gHwK' M₀ π (keys f).1 (keys f).2 y)

theorem cellCost_of_mem {A : Type} [DecidableEq A] {E : Finset A} {a : A} (h : a ∈ E) :
    cellCost E a = 0 :=
  ite_eq_left h

/-- **The structural programs of user `i` are free** for the full charge at the global sets. -/
theorem zeroOnPath_user (i : Fin n) : ZeroOnPath M (gFull M₀ π y f M) π (M₀ i) (y i) f := by
  refine ⟨fun _ ↦ rfl, fun r _ ↦ ?_, fun r _ ↦ ?_, fun r _ ↦ ?_⟩
  · refine cellCost_of_mem (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
    exact mem_image_of_mem (capAt (M₀ i) π (y i) f) (mem_univ r)
  · refine cellCost_of_mem (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
    exact mem_image_of_mem (xp (M₀ i) (y i)) (mem_univ r)
  · refine cellCost_of_mem (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩)
    exact mem_image_of_mem (fun r ↦ (midAt (M₀ i) π (y i) f r).1) (mem_univ r)

/-- The same for the weighted charge `c · fullCost`. -/
theorem zeroOnPath_user_w (i : Fin n) (c : ℕ) :
    ZeroOnPath M (Parallel.Qrpm.Scan.wCost (gHwH M₀ π (keys f).1 (keys f).2 y) (gHwK M₀ y)
      (gHwK' M₀ π (keys f).1 (keys f).2 y) c) π (M₀ i) (y i) f := by
  have h := zeroOnPath_user M₀ π y f M i
  exact ⟨fun T ↦ (congrArg (c * ·) (h.record T)).trans c.mul_zero,
    fun r x ↦ (congrArg (c * ·) (h.programH r x)).trans c.mul_zero,
    fun r x ↦ (congrArg (c * ·) (h.programK r x)).trans c.mul_zero,
    fun r x ↦ (congrArg (c * ·) (h.programK' r x)).trans c.mul_zero⟩

end path

/-! ## Signing and setup of one user -/

section user

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  {n : ℕ} (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X)
  (f : JointKey) (us : Req → Mark M)

/-- The weighted charge of the cut at the global structural sets of the users' material. -/
noncomputable abbrev liveCost (S M : Type) (c : ℕ) : (recHwSpec X Z S M).Port → ℕ :=
  letI := p.params
  Parallel.Qrpm.Scan.wCost (gHwH (mats p A T) π (keys f).1 (keys f).2 y) (gHwK (mats p A T) y)
    (gHwK' (mats p A T) π (keys f).1 (keys f).2 y) c

/-- The full charge at the global structural sets of the users' material. -/
noncomputable abbrev liveFull (S M : Type) : (recHwSpec X Z S M).Port → ℕ :=
  letI := p.params
  fullCost (gHwH (mats p A T) π (keys f).1 (keys f).2 y) (gHwK (mats p A T) y)
    (gHwK' (mats p A T) π (keys f).1 (keys f).2 y)

/-- **A realized signature of user `i` costs at most `gSign p`**, a repeat or a failed scan
included: at most `3 (L + 3 J)` read cells of charge `G`, structural installs free. -/
theorem publish_live (i : Fin n) (R : Bases) (m : Req) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment (y i) f) (T i))
      (publishSign π p (A i) (T i) R us m B))
      (portCharge (liveCost π p A T y f Joint.Coord M gDirect)) (gSign p) := by
  let _ := p.params
  rw [gSign_eq]
  exact Parallel.Qrpm.publish_cost_le π p (A i) (T i) (y i) f us
    (zeroOnPath_user_w (mats p A T) π y f M i gDirect) (r := gDirect) (fun _ ↦ le_rfl) R m B

/-- **The setup of user `i` is free** for any charge vanishing on records and on the structural
programs of user `i`. -/
theorem setup_free {κ : (Machine p M).Port → ℕ} (i : Fin n)
    (hκ : letI := p.params; ZeroOnPath M κ π (mats p A T i) (y i) f) :
    letI := p.params
    IFreeM.IsChargeBound (setup π p (A i) (T i) (y i) f M) (portCharge κ) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_path_cost π p (A i) (T i) U (y i) f hκ none)
      fun _ ↦ ?_
  all_goals exact fetchAt_charge _ _ hκ.record _ (IFreeM.isChargeBound_pure _ _)

/-- The setup of user `i` is free for the full charge at the global sets. -/
theorem setup_live_full (i : Fin n) :
    letI := p.params
    IFreeM.IsChargeBound (setup π p (A i) (T i) (y i) f M)
      (portCharge (liveFull π p A T y f Joint.Coord M)) 0 :=
  let _ := p.params
  setup_free π p A T y f i (zeroOnPath_user (mats p A T) π y f M i)

/-- The setup of user `i` is free for the weighted charge at the global sets. -/
theorem setup_live (i : Fin n) (c : ℕ) :
    letI := p.params
    IFreeM.IsChargeBound (setup π p (A i) (T i) (y i) f M)
      (portCharge (liveCost π p A T y f Joint.Coord M c)) 0 :=
  let _ := p.params
  setup_free π p A T y f i (zeroOnPath_user_w (mats p A T) π y f M i c)

end user

/-! ## In the joint machine -/

section joint

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M)

/-- The weighted charge of the cut on the joint machine at the global world `w`. -/
noncomputable abbrev jointCost (c : ℕ) : (@Machineₙ p.params M n).Port → ℕ :=
  letI := p.params
  liveCost π p A (table w) (ys w) (fs w) (Coord n) (Fin n → M) c

/-- The full charge on the joint machine at the global world `w`. -/
noncomputable abbrev jointFull : (@Machineₙ p.params M n).Port → ℕ :=
  letI := p.params
  liveFull π p A (table w) (ys w) (fs w) (Coord n) (Fin n → M)

/-- **The lifted signer of user `i` costs at most `gSign p`** on the joint machine. -/
theorem issue_live (i : Fin n) (R : Bases) (m : Req) (B : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT w (liftₙ i (publishSign π p (A i) (table w i) R us m B)))
      (portCharge (jointCost π p A w gDirect)) (gSign p) := by
  let _ := p.params
  refine liftₙ_cost i _ w ?_
  have he : (fun j ↦ jointCost (M := M) π p A w gDirect ((lane i).recPort j)) =
      liveCost π p A (table w) (ys w) (fs w) Joint.Coord M gDirect :=
    funext fun j ↦ wCost_recPort (lane i) _ _ _ gDirect j
  rw [he, restrict_eq]
  exact publish_live π p A (table w) (ys w) (fs w) us i R m B

/-- **The lifted setup of user `i` is free** for the full charge on the joint machine. -/
theorem setupR_live_full (i : Fin n) :
    letI := p.params
    IFreeM.IsChargeBound
      (liftRₙ i (setup π p (A i) (table w i) (ys w i) (fs w) M))
      (portCharge (jointFull (M := M) π p A w)) 0 := by
  let _ := p.params
  refine liftRₙ_cost i _ ?_
  have he : (fun j ↦ jointFull (M := M) π p A w ((lane i).recPort j)) =
      liveFull π p A (table w) (ys w) (fs w) Joint.Coord M :=
    funext fun j ↦ fullCost_recPort (lane i) _ _ _ j
  rw [he]
  exact setup_live_full π p A (table w) (ys w) (fs w) i

/-- **The lifted setup of user `i` is free** for the weighted charge on the joint machine. -/
theorem setupR_live (i : Fin n) (c : ℕ) :
    letI := p.params
    IFreeM.IsChargeBound
      (liftRₙ i (setup π p (A i) (table w i) (ys w i) (fs w) M))
      (portCharge (jointCost (M := M) π p A w c)) 0 := by
  let _ := p.params
  refine liftRₙ_cost i _ ?_
  have he : (fun j ↦ jointCost (M := M) π p A w c ((lane i).recPort j)) =
      liveCost π p A (table w) (ys w) (fs w) Joint.Coord M c :=
    funext fun j ↦ wCost_recPort (lane i) _ _ _ c j
  rw [he]
  exact setup_live π p A (table w) (ys w) (fs w) i c

end joint

/-! ## The potential at entry -/

section entry

variable {n : ℕ} {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (P root : Fin n → Bytes) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (Hh : Finset Z)
  (Hk Hk' : Finset X) (m₀ : Finset S × M)

/-- Every global weight is at most the number of labels. -/
theorem gWeights_le_card (t : Memo (Key n)) :
    (gWeights P root k k' π t).Le (Fintype.card (GLab n)) := by
  refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    dsimp only [gWeights, gFiberWeights] <;> exact card_le_univ _

/-- **The global potential vanishes after a free setup**, at every memo: the setup installs only
cells of the exclusion sets and empties live cells. -/
theorem entry_zero {setup : QComp (recHwSpec X Z S M) U U Unit}
    (hs : IFreeM.IsChargeBound setup (portCharge (fullCost Hh Hk Hk' (S := S) (M := M))) 0)
    (t : Memo (Key n)) :
    load (gPot P root k k' π Hh Hk Hk') t
      (Cut.after (runtimeR m₀) setup ((SubState.basis ()).prod (runtimeR m₀).init)) = 0 := by
  have hg := FullPrior.growth Hh Hk Hk' (S := S) (M := M) m₀
  have hentry := Cut.growth_run (ρ := (SubState.basis ()).prod (runtimeR m₀).init)
    (t := 0) hg hs (FullPrior.supportedOn_init _ _ _ m₀ (SubState.basis ()).matrix) ()
  refine Parallel.Amortized.mean_eq_zero_of_supp (hentry.imp fun a ha ↦ ?_)
  have h0 : fullGrade Hh Hk Hk' a.2 = 0 := Nat.le_zero.mp ha
  have hle := Parallel.Qrpm.Scan.weightGrade_le_mul Hh Hk Hk'
    (gWeights_le_card P root k k' π t) a.2
  rw [h0, Nat.mul_zero] at hle
  exact hle

/-- **The joint setup prefix is free** for the full charge at the global structural sets. -/
theorem setupPrefix_live {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (A : Fin n → Word)
    (w : @World p.params n) :
    IFreeM.IsChargeBound (setupPrefix (M := M) π p A w) (portCharge (jointFull (M := M) π p A w))
      0 :=
  Multi.Shared.seqUnit_cost fun i ↦ setupR_live_full π p A w i

/-- **The global potential of the joint entry state vanishes**, at every memo, for any public
words and roots of the digest labels. -/
theorem entry_live {M : Type} [Fintype M] [DecidableEq M] (p : Profile) (A : Fin n → Word)
    (w : @World p.params n) (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (t : Memo (Key n)) :
    letI := p.params
    load (gPot P root (keys (fs w)).1 (keys (fs w)).2 π
        (gHwH (mats p A (table w)) π (keys (fs w)).1 (keys (fs w)).2 (ys w))
        (gHwK (mats p A (table w)) (ys w))
        (gHwK' (mats p A (table w)) π (keys (fs w)).1 (keys (fs w)).2 (ys w))) t
      (Cut.after (runtimeR m₀) (setupPrefix π p A w)
        ((SubState.basis ()).prod (runtimeR m₀).init)) = 0 := by
  let _ := p.params
  exact entry_zero P root _ _ π _ _ _ m₀ (setupPrefix_live π p A w) t

end entry

end leanSphincs.QuantumGame.Multi.Qrpm

end
