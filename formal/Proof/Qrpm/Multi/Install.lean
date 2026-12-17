module

public import Proof.Qrpm.Multi.Template
public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.InstallCost
public import Proof.Qrom.Multi.Sequence

@[expose] public section

/-!
# The joint setup of all users

`initialStage π p P` is one user's scalar setup: the public boundary fetch, the installation of
the empty batch (all initial rows, including inactive positions) and the root fetch; it returns
the fetched table and public data. `setupₙ π p A` runs the lifted initial stages of all users in
the order `0, …, n-1` in **one** joint machine with one record set and one hardwired memory.

* `initialStage_legal`, `setupₙ_legal`: reveals before programs, labels kept.
* `initialStage_cost`, `setupₙ_cost`: free in every ledger with free record and program ports.
* `initialStage_erases`, `setupₙ_erases`: on every hardwiring `L` programming each user's frozen
  rows (`HoldsAll`), with injective capacities per user, the setup erases to the fetched data
  `dataₙ`. The shared keys `fs w` are the same for every user.
* `initial_return`, `setup_return`: at a fixed world the classical returns are resolved; the setup
  is the sequence of the users' realized scalar setups `Staged.Pruning.setup` (`setupPrefix`),
  lifted to their lanes.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security _root_.leanSphincs.Security.GraphView
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private
open Stopped (Erases)
open GraphSigner (Fetch Legal legal_pure Fetch.legal Fetch.erases Fetch.cost boundary boundary_get
  surrogate_congr install_erases Batch)
open scoped Classical

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)

/-! ## One user -/

/-- **The initial stage of one user**: the public boundary, the installation of the empty batch,
the root. Returns the fetched table and public data. -/
noncomputable def initialStage (P : Word) :
    QComp (Kit (@Values p.params) M) U U (Table × @PublicData p.params) :=
  letI := p.params
  (boundary Val).next fun t ↦ (install π p P t U none).bind fun _ ↦
    (schedule p P t).initial.next fun d ↦ QuantumComp₂.pure (t, d)

theorem initialStage_legal (P : Word) : Legal (initialStage (M := M) π p P) := by
  let _ := p.params
  exact Fetch.legal _ fun t ↦ (install_legal π p P t U none).bind fun _ ↦
    Fetch.legal _ fun _ ↦ legal_pure _

theorem initialStage_cost (P : Word) (v : (s : @Joint.Coord p.params) → @Values p.params s)
    (κ : (recHwSpec X Z (@Joint.Coord p.params) M).Port → ℕ) (hz : ∀ T, κ (.inr T) = 0)
    (hp : ∀ c, κ (.inl (.inr c)) = 0) :
    IFreeM.IsChargeBound (realizeT v (initialStage (M := M) π p P)) (portCharge κ) 0 := by
  let _ := p.params
  refine Fetch.cost v κ hz _ fun t ↦ ?_
  rw [realizeT_bind₂]
  exact (FreeM₂.isChargeBound_bind (n₂ := 0) (install_charge π p P t U v κ hz hp none)
    fun _ ↦ Fetch.cost (k := fun d ↦ QuantumComp₂.pure (t, d)) v κ hz _ fun _ ↦ by
        exact IFreeM.isChargeBound_pure (P := QuantumComp.toIPFunctor _ _) _ _).mono
      (Nat.zero_add _).le

theorem schedule_congr (P : Word) {T T' : Table} (h : T' Surrogates.slot = T Surrogates.slot) :
    schedule p P T' = schedule p P T := by
  unfold schedule
  rw [surrogate_congr p P T h]

/-- The installation of user `P`'s rows erases on every hardwiring holding its frozen rows. -/
theorem install_erases_on (P : Word) (T : Table) (B : QReg) (y : @Round p.params → X)
    (f : JointKey) (hi : Function.Injective (@capAt p.params (material p P T) π y f))
    {L : Hw X Z} (hL : ∀ c, ProgOf (@frozen p.params (material p P T) π y f) c → ProgOf L c)
    (g : @Batch p.params) :
    letI := p.params
    Erases L (GraphSigner.assign (V := Val) (assignment y f) T) (install (M := M) π p P T B g)
      (QuantumComp₂.pure ()) :=
  Erases.mono hL (install_erases_rows π p P T B y f hi g)

/-- **The initial stage erases** to the fetched public slot and the root. -/
theorem initialStage_erases (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
    (hi : Function.Injective (@capAt p.params (material p P T) π y f)) {L : Hw X Z}
    (hL : ∀ c, ProgOf (@frozen p.params (material p P T) π y f) c → ProgOf L c) :
    letI := p.params
    Erases L (GraphSigner.assign (V := Val) (assignment y f) T) (initialStage (M := M) π p P)
      (QuantumComp₂.pure ((boundary Val).get (GraphSigner.assign (V := Val) (assignment y f) T),
        (schedule p P T).initial.get (GraphSigner.assign (V := Val) (assignment y f) T))) := by
  let _ := p.params
  refine Fetch.erases _ ?_
  have hb := boundary_get (V := Val) T (assignment y f)
  rw [install_congr π p P T U hb, schedule_congr p P hb]
  exact install_erases (install_erases_on π p P T U y f hi hL none) (Fetch.erases _ (Erases.pure _))

/-! ## All users -/

variable {n : ℕ}

/-- **The joint setup**: the initial stages of all users in one machine, user `0` first. -/
noncomputable def setupₙ (A : Fin n → Word) :
    QComp (@Kitₙ p.params M n) U U (Fin n → Table × @PublicData p.params) :=
  letI := p.params
  Multi.seqUsers n fun i ↦ liftₙ i (initialStage π p (A i))

theorem setupₙ_legal (A : Fin n → Word) : Legal (setupₙ (M := M) π p A) := by
  let _ := p.params
  exact Multi.seqUsers_legal fun i ↦ liftₙ_legal i (initialStage_legal π p (A i))

/-- **The setup is free** for every ledger with free record and program ports. -/
theorem setupₙ_cost (A : Fin n → Word) (κ : (@Machineₙ p.params M n).Port → ℕ)
    (hz : ∀ T, κ (.inr T) = 0) (hp : ∀ c, κ (.inl (.inr c)) = 0) (w : @World p.params n) :
    IFreeM.IsChargeBound (realizeT w (setupₙ (M := M) π p A)) (portCharge κ) 0 := by
  let _ := p.params
  exact Multi.seqUsers_cost w κ fun i ↦ liftₙ_cost i κ w
    (initialStage_cost π p (A i) _ _ (fun _ ↦ hz _) (fun _ ↦ hp _))

/-- **A hardwiring holding every user's frozen rows**, with the shared keys. -/
def HoldsAll (A : Fin n → Word) (w : @World p.params n) (L : Hw X Z) : Prop :=
  letI := p.params
  ∀ i c, ProgOf (frozen (material p (A i) (table w i)) π (ys w i) (fs w)) c → ProgOf L c

/-- Every user's frozen capacities are injective. -/
def CapsInj (A : Fin n → Word) (w : @World p.params n) : Prop :=
  letI := p.params
  ∀ i, Function.Injective (capAt (material p (A i) (table w i)) π (ys w i) (fs w))

variable (A : Fin n → Word)

/-- The fetched tables and public data of all users at the world `w`. -/
noncomputable def dataₙ (w : @World p.params n) : Fin n → Table × @PublicData p.params :=
  letI := p.params
  fun i ↦ ((boundary Val).get (restrict w i),
    (schedule p (A i) (table w i)).initial.get (restrict w i))

/-- The boundary fetch of a user returns the public slot of its table. -/
theorem boundary_slot (w : @World p.params n) (i : Fin n) :
    letI := p.params
    (boundary Val).get (restrict w i) Surrogates.slot = table w i Surrogates.slot := by
  let _ := p.params
  rw [restrict_eq]
  exact boundary_get (V := Val) _ _

/-- The fetched table has the public slot of the user's table. -/
theorem dataₙ_slot (w : @World p.params n) (i : Fin n) :
    (dataₙ p A w i).1 Surrogates.slot = @table p.params n w i Surrogates.slot :=
  boundary_slot p w i

/-- The fetched schedule is the schedule of the user's table. -/
theorem schedule_dataₙ (w : @World p.params n) (i : Fin n) :
    schedule p (A i) (dataₙ p A w i).1 = schedule p (A i) (@table p.params n w i) :=
  schedule_congr p (A i) (dataₙ_slot p A w i)

/-- **The joint setup erases on a shared hardwiring** to the fetched data. -/
theorem setupₙ_erases {w : @World p.params n} {L : Hw X Z} (hL : HoldsAll π p A w L)
    (hi : CapsInj π p A w) :
    Erases L w (setupₙ (M := M) π p A) (QuantumComp₂.pure (dataₙ p A w)) := by
  let _ := p.params
  refine Multi.seqUsers_erases fun i ↦ liftₙ_erases i ?_
  have h := initialStage_erases (M := M) π p (A i) (table w i) (ys w i) (fs w) (hi i) (hL i)
  rw [← restrict_eq] at h
  exact h

/-! ## Resolved returns at a fixed world -/

/-- The users' realized scalar setups in order, each in its lane. -/
noncomputable def setupPrefix (w : @World p.params n) : QComp (@Machineₙ p.params M n) U U Unit :=
  letI := p.params
  Multi.Shared.seqUnit n fun i ↦
    liftRₙ i (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M)

/-- The public slot, not the private expansion, is returned by the boundary read. -/
theorem initial_return (w : @World p.params n) (i : Fin n) :
    letI := p.params
    realizeT (restrict w i) (initialStage (M := M) π p (A i)) =
      (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M).bind fun _ ↦
        QuantumComp₂.pure (dataₙ p A w i) := by
  let _ := p.params
  have ht := boundary_slot p w i
  have hw : restrict w i = Pruning.world p (table w i) (ys w i) (fs w) := restrict_eq w i
  unfold initialStage Pruning.setup
  dsimp only
  rw [← hw]
  erw [Cut.fetch_bind, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  rw [install_congr π p (A i) _ U ht, schedule_congr p (A i) ht]
  erw [realizeT_bind₂, QuantumComp₂.bind_assoc]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [Cut.fetch_bind]
  rfl

/-- **The joint setup resolves** to the setup prefix followed by the fetched data. -/
theorem setup_return (w : @World p.params n) :
    realizeT w (setupₙ (M := M) π p A) =
      (setupPrefix π p A w).bind fun _ ↦ QuantumComp₂.pure (dataₙ p A w) := by
  let _ := p.params
  unfold setupₙ setupPrefix
  refine Multi.Shared.realize_seqUsers w _ _ _ fun i ↦ ?_
  exact (realizeT_liftₙ w i (initialStage π p (A i))).trans
    ((congrArg (liftRₙ i) (initial_return π p A w i)).trans
      (liftRₙ_bind i (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M)
        (fun _ ↦ QuantumComp₂.pure (dataₙ p A w i))))

end leanSphincs.QuantumGame.Multi.Qrpm
