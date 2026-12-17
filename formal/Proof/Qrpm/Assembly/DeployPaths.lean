module

public import Proof.Qrpm.Assembly.DeployProg
public import Proof.Qrpm.Assembly.WindowCut
public import Proof.Qrpm.Assembly.JointCoords
public import Proof.Qrom.Assembly.Coordinates

@[expose] public section

/-!
# The concrete poststates of the QRPM `setup`, `entry` and `install`

All three channels. Realized at the world `assign (assignment y f) T`, a structural round programs
`k` at its entering rate, `k'` at its intermediate rate and `h` at its capacity (`roundProgs`); a
path runs its rounds in order (`pathProgs`), and a batch its paths (`batchProgs`). The realized
`install π p P T B g` moves the label `(databases, hardwired cells)` exactly by these programs
(`runs_install`), and for injective capacities every program agrees with the full frozen register
`frozen`, so the move is `stamp3 (batchProgs g) frozen`: the databases erased on the programmed
cells, those cells hardwired to their frozen values (`runs_install_stamp`).

On the oracle runtime (`installPost`):
* `install_mass_eq`, `install_mass_le`, `install_supp`: exact transport, pushforward of pre/post
  events on the support, support law;
* `install_keeps`: every hardwired `h`, `k`, `k'` cell lies in `frozen`, the rows of every installed
  batch are hardwired, and no contact with the uninstalled frozen rows persists;
* `install_shrinks`: the live databases only lose cells.

`setup` moves by the stamp of batch `none` (`setup_moves`, `setup_mass_le`), and `entry` is supported
on the empty databases with hardwired cells exactly `initW` (`entry_supp`), satisfying the invariant
of batch `none` (`entry_keeps`).
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning.Deploy

open Paths Core GraphLabels Load Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge
  Security Security.Graph Security.GraphView Concrete _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly.Deploy
open scoped ENNReal Classical
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.Deploy (dw)

/-! ## The programs of a path -/

section paths

variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)

/-- The programs of a structural round entered at its actual entrance. -/
def roundProgs (r : Round) : List (HwProg X Z) :=
  [.programK (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val).1
      (f (.inl (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val).1)),
    .programK' (midAt mat π y f r).1 (f (.inr (midAt mat π y f r).1)),
    .programH (capAt mat π y f r) (y r - (midAt mat π y f r).1)]

/-- The programs of the rounds `0, …, j` of a path, in order. -/
def pathProgs (s : Position) : (j : ℕ) → j < nBlk s → List (HwProg X Z)
  | 0, h => roundProgs π mat y f (atBlock s 0 h)
  | j + 1, h => pathProgs s j (by omega) ++ roundProgs π mat y f (atBlock s (j + 1) h)

/-- The programs of a batch: the full paths of its rows. -/
noncomputable def batchProgs (g : Batch) : List (HwProg X Z) :=
  (pathRows g).flatMap fun s ↦ pathProgs π mat y f s (nBlk s - 1) (by have := nBlk_pos s; omega)

variable (hi : Function.Injective (capAt mat π y f))
include hi

theorem roundProgs_frozen (r : Round) : ∀ c ∈ roundProgs π mat y f r, ProgOf (frozen mat π y f) c := by
  intro c hc
  simp only [roundProgs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · have h := program_k π mat y f r
    unfold xp at h
    rwa [← entr_fst mat π (keys f).1 (keys f).2] at h
  · exact program_k' π mat y f r
  · exact program_h π mat y f hi r

theorem pathProgs_frozen (s : Position) (j : ℕ) (hj : j < nBlk s) :
    ∀ c ∈ pathProgs π mat y f s j hj, ProgOf (frozen mat π y f) c := by
  induction j with
  | zero => exact roundProgs_frozen π mat y f hi _
  | succ j ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih (by omega) c hc
    · exact roundProgs_frozen π mat y f hi _ c hc

/-- Every program of every batch agrees with the full frozen register. -/
theorem batchProgs_frozen (g : Batch) : ∀ c ∈ batchProgs π mat y f g, ProgOf (frozen mat π y f) c := by
  intro c hc
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.mp hc
  exact pathProgs_frozen π mat y f hi s _ _ c hs

end paths

/-! ## The realized paths -/

section runs

variable [Params] {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (mat : Mat)
  (y : Round → X) (f : JointKey) (T : Private.Table) (m₀ : Finset Joint.Coord × M) {B : QReg}
  {α : Type}

theorem runs_openRound (r : Round) (k : X × Z → QComp (Joint.Circuit M) B B α)
    (G : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (hk : Runs (GraphSigner.assign (V := Val) (assignment y f) T) m₀ (k (y r, capAt mat π y f r)) G) :
    Runs (GraphSigner.assign (V := Val) (assignment y f) T) m₀
      (Joint.openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k)
      fun c ↦ G (listEff (roundProgs π mat y f r) c) := by
  unfold Joint.openRound Joint.peek
  dsimp only
  refine runs_reveal _ _ _ fun _ ↦ runs_reveal _ _ _ fun _ ↦ runs_reveal _ _ _ fun _ ↦ ?_
  exact Runs.congr _ _ (runs_prog _ _ _ trivial (runs_prog _ _ _ trivial
    (runs_prog _ _ _ trivial hk))) fun _ ↦ rfl

theorem runs_openThrough (s : Position) (j : ℕ) (hj : j < nBlk s)
    (k : X × Z → QComp (Joint.Circuit M) B B α) (G : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (hk : Runs (GraphSigner.assign (V := Val) (assignment y f) T) m₀
      (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj))) G) :
    Runs (GraphSigner.assign (V := Val) (assignment y f) T) m₀
      (Joint.openThrough π s (bl mat y s) j hj k)
      fun c ↦ G (listEff (pathProgs π mat y f s j hj) c) := by
  induction j generalizing k G with
  | zero => exact runs_openRound π mat y f T m₀ (atBlock s 0 hj) k G hk
  | succ j ih =>
    rw [Joint.openThrough]
    refine Runs.congr _ _ (ih (by omega) _
      (fun c ↦ G (listEff (roundProgs π mat y f (atBlock s (j + 1) hj)) c)) ?_)
      fun c ↦ by rw [pathProgs, listEff_append]
    have he : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [he]
    exact runs_openRound π mat y f T m₀ (atBlock s (j + 1) hj) k G hk

end runs

section install

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey)
  (m₀ : Finset (@Joint.Coord p.params) × M) (B : QReg)

theorem runs_emit (s : @Position p.params) :
    letI := p.params
    Runs (world p T y f) m₀ (emit (M := M) π p P T B s)
      (listEff (pathProgs π (material p P T) y f s (nBlk s - 1)
        (by have := nBlk_pos s; omega))) := by
  let _ := p.params
  unfold emit
  refine runs_next _ _ _ ?_
  change Runs (world p T y f) m₀ (Joint.openThrough π s (blocks
    (((reader p P T).payload (material p P T).P s).get (assign (V := Val) (assignment y f) T)))
      (nBlk s - 1) _ fun _ ↦ QuantumComp₂.pure ()) _
  rw [payload_eq p P T y f s]
  exact Runs.congr _ _ (runs_openThrough π (material p P T) y f T m₀ s _ _
    (fun _ ↦ QuantumComp₂.pure ()) id (runs_pure _ _ ())) fun _ ↦ rfl

/-- **The law of `install`**: the programs of the batch, in order. -/
theorem runs_install (g : @Batch p.params) :
    letI := p.params
    Runs (world p T y f) m₀ (install (M := M) π p P T B g)
      (listEff (batchProgs π (material p P T) y f g)) := by
  let _ := p.params
  exact Runs.congr _ _ (runs_batch _ m₀ _ (fun s ↦ runs_emit π p P T y f m₀ B s) (pathRows g))
    fun c ↦ foldl_listEff _ _ c

/-- The full frozen register. -/
noncomputable abbrev full : Hw X Z :=
  letI := p.params
  frozen (material p P T) π y f

/-- The stamp of batch `g`. -/
noncomputable abbrev stampOf (g : @Batch p.params) : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z :=
  letI := p.params
  stamp3 (batchProgs π (material p P T) y f g) (full π p P T y f)

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))
include hi

/-- **The law of `install` for injective capacities**: the frozen register stamped on the cells of
the batch, the live databases erased there. -/
theorem runs_install_stamp (g : @Batch p.params) :
    letI := p.params
    Runs (world p T y f) m₀ (install (M := M) π p P T B g)
      (stamp3 (batchProgs π (material p P T) y f g) (frozen (material p P T) π y f)) := by
  let _ := p.params
  exact Runs.congr _ _ (runs_install π p P T y f m₀ B g)
    (listEff_eq_stamp3 _ _ (batchProgs_frozen π (material p P T) y f hi g))

end install

/-! ## The poststate of `install` on the oracle runtime -/

section post

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (m₀ : M) (B : QReg)
  (hi : Function.Injective (@capAt p.params (material p P T) π y f))
  (g : @Batch p.params) (ρ : SubState (B × (oracle p m₀).D))

/-- The poststate of `install` on the oracle runtime, at its unique outcome. -/
noncomputable abbrev installPost : SubState (B × (oracle p m₀).D) :=
  letI := p.params
  ((oracle p m₀).run₂ .instruments (realizeT (world p T y f) (install π p P T B g))).post ρ ()

include hi in
/-- **Exact transport of the diagonal mass** of any event of the label. -/
theorem install_mass_eq (C : Set (DbReg X Z × Hw X Z)) :
    diagMass {a | dw a.2 ∈ C} (installPost π p P T y f m₀ B g ρ).matrix =
      diagMass {a | stampOf π p P T y f g (dw a.2) ∈ C} ρ.matrix := by
  have h := runs_install_stamp π p P T y f (∅, m₀) B hi g ρ.matrix ρ.posSemidef C
  rwa [tsum_fintype, Fintype.sum_unique] at h

include hi in
/-- **Pushforward of pre/post events** on the support `Sp`. -/
theorem install_mass_le {Sp : Set (Store p M)} (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0)
    (B' Bp : Set (Store p M))
    (hB : ∀ s ∈ Sp, ∀ s', dw s' = stampOf π p P T y f g (dw s) → s' ∈ B' → s ∈ Bp) :
    diagMass (Prod.snd ⁻¹' B') (installPost π p P T y f m₀ B g ρ).matrix ≤
      diagMass (Prod.snd ⁻¹' Bp) ρ.matrix :=
  (runs_install_stamp π p P T y f (∅, m₀) B hi g).mass_le ρ.posSemidef ()
    (Sp := Prod.snd ⁻¹' Sp) hS _ fun a ha q he hq ↦ hB a.2 ha q.2 he hq

include hi in
/-- **The support law**: every post label is the stamp of a label on the support. -/
theorem install_supp {Sp : Set (Store p M)} (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) :
    diagMass (Prod.snd ⁻¹' {s' | ∀ s ∈ Sp, dw s' ≠ stampOf π p P T y f g (dw s)})
      (installPost π p P T y f m₀ B g ρ).matrix = 0 :=
  nonpos_iff_eq_zero.mp ((install_mass_le π p P T y f m₀ B hi g ρ hS
    {s' | ∀ s ∈ Sp, dw s' ≠ stampOf π p P T y f g (dw s)} ∅
    fun s hs _ he h' ↦ h' s hs he).trans_eq (diagMass_empty' _))

include hi in
/-- **The live databases shrink**: every post state's databases are inside those of a state of
the support. -/
theorem install_shrinks {Sp : Set (Store p M)} (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) :
    diagMass (Prod.snd ⁻¹' {s' | ∀ s ∈ Sp, ¬Within s'.1 s.1})
      (installPost π p P T y f m₀ B g ρ).matrix = 0 := by
  refine nonpos_iff_eq_zero.mp ((install_mass_le π p P T y f m₀ B hi g ρ hS
    {s' | ∀ s ∈ Sp, ¬Within s'.1 s.1} ∅ fun s hs s' he h' ↦ h' s hs ?_).trans_eq
    (diagMass_empty' _))
  rw [show s'.1 = (stampOf π p P T y f g (dw s)).1 from congrArg Prod.fst he]
  exact db_within_stamp3 _ _ (dw s)

/-- The invariant of the installed batches `bs`: every hardwired cell in the full frozen
register, no contact with its uninstalled rows, and the rows of every installed batch hardwired. -/
def Good (bs : List (@Batch p.params)) (s : Store p M) : Prop :=
  Within s.2.1 (full π p P T y f) ∧ Free (full π p P T y f) s.2.1 s.1 ∧
    ∀ g ∈ bs, ∀ c ∈ (letI := p.params; batchProgs π (material p P T) y f g), ProgOf s.2.1 c

theorem progOf_within {W W' : Hw X Z} (h : Within W W') {c : HwProg X Z} (hc : ProgOf W c) :
    ProgOf W' c := by
  cases c with
  | programH z x => exact h.1 z x hc
  | programK x z => exact h.2.1 x z hc
  | programK' x z => exact h.2.2 x z hc

include hi in
/-- **Installing a batch keeps the invariant** and adds its rows. -/
theorem install_keeps (bs : List (@Batch p.params))
    (hS : diagMass (Prod.snd ⁻¹' {s | Good π p P T y f bs s}ᶜ) ρ.matrix = 0) :
    diagMass (Prod.snd ⁻¹' {s | Good π p P T y f (g :: bs) s}ᶜ)
      (installPost π p P T y f m₀ B g ρ).matrix = 0 := by
  let _ := p.params
  refine nonpos_iff_eq_zero.mp ((install_mass_le π p P T y f m₀ B hi g ρ hS
    {s | Good π p P T y f (g :: bs) s}ᶜ ∅ fun s hs s' he h' ↦ h' ?_).trans_eq
    (diagMass_empty' _))
  have hw : s'.2.1 = (stampOf π p P T y f g (dw s)).2 := congrArg Prod.snd he
  have hd : s'.1 = (stampOf π p P T y f g (dw s)).1 := congrArg Prod.fst he
  refine ⟨?_, ?_, fun g' hg' c hc ↦ ?_⟩
  · rw [hw]
    exact within_stamp3 _ _ (dw s) hs.1
  · rw [hw, hd]
    exact free_stamp3 _ _ (dw s) hs.2.1
  · rw [hw]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact progOf_stamp3 _ _ (dw s) hc (batchProgs_frozen π (material p P T) y f hi g' c hc)
    · exact progOf_within (within_stamp3_self _ _ (dw s) hs.1) (hs.2.2 g' hg' c hc)

end post

/-! ## Setup and the entry state -/

section setup

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (m₀ : M)
  (hi : Function.Injective (@capAt p.params (material p P T) π y f))

/-- The empty databases. -/
def emptyDb : DbReg X Z := (Database.empty, Database.empty, Database.empty)

/-- The hardwired cells after setup: the full frozen register on the programs of batch `none`. -/
noncomputable def initW : Hw X Z := (stampOf π p P T y f none (emptyDb, hwEmpty X Z)).2

include hi in
/-- **The law of `setup`**: it moves the label by the stamp of batch `none`. -/
theorem setup_moves :
    MovesR (∅, m₀) ((oracle p m₀).run₂ .instruments (setup π p P T y f M))
      (stampOf π p P T y f none) := by
  let _ := p.params
  have e : setup π p P T y f M = QuantumComp₂.bind
      (realizeT (world p T y f) ((boundary Val).next
        (fun _ ↦ QuantumComp₂.pure ()) : QComp (Kit Values M) U U Unit)) fun _ ↦
      QuantumComp₂.bind (realizeT (world p T y f) (install (M := M) π p P T U none)) fun _ ↦
        realizeT (world p T y f) ((schedule p P T).initial.next
          (fun _ ↦ QuantumComp₂.pure ()) : QComp (Kit Values M) U U Unit) := rfl
  have h1 : Runs (world p T y f) (∅, m₀) ((boundary Val).next
      (fun _ ↦ QuantumComp₂.pure ()) : QComp (Kit Values M) U U Unit) id :=
    runs_tick (good := fun _ ↦ True) (world p T y f) (∅, m₀) (B := U) (boundary Val)
  have h3 : Runs (world p T y f) (∅, m₀) ((schedule p P T).initial.next
      (fun _ ↦ QuantumComp₂.pure ()) : QComp (Kit Values M) U U Unit) id :=
    runs_tick (good := fun _ ↦ True) (world p T y f) (∅, m₀) (B := U) (schedule p P T).initial
  have h2 := runs_install_stamp π p P T y f (∅, m₀) U hi none
  rw [e]
  erw [run₂_bind]
  refine Moves.bind_eq (g' := stampOf π p P T y f none) h1 (fun _ ↦ ?_) fun _ ↦ rfl
  erw [run₂_bind]
  exact Moves.bind_eq (g := stampOf π p P T y f none) (g' := id) h2 (fun _ ↦ h3) fun _ ↦ rfl

include hi in
theorem setup_mass_le (ρ : SubState (U × (oracle p m₀).D)) {Sp : Set (Store p M)}
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) (B' Bp : Set (Store p M))
    (hB : ∀ s ∈ Sp, ∀ s', dw s' = stampOf π p P T y f none (dw s) → s' ∈ B' → s ∈ Bp) :
    diagMass (Prod.snd ⁻¹' B') (Cut.after (oracle p m₀) (setup π p P T y f M) ρ).matrix ≤
      diagMass (Prod.snd ⁻¹' Bp) ρ.matrix :=
  (setup_moves π p P T y f m₀ hi).mass_le ρ.posSemidef () (Sp := Prod.snd ⁻¹' Sp) hS _
    fun a ha q he hq ↦ hB a.2 ha q.2 he hq

theorem stamp_init :
    stampOf π p P T y f none (emptyDb, hwEmpty X Z) = (emptyDb, initW π p P T y f) := by
  refine Prod.ext (Prod.ext (funext fun z ↦ ?_) (Prod.ext (funext fun x ↦ ?_)
    (funext fun x ↦ ?_))) rfl <;> (simp only [stampOf, stamp3]; split <;> rfl)

include hi in
/-- **The entry state**: supported on the empty databases with hardwired cells exactly
`initW`. -/
theorem entry_supp :
    diagMass (Prod.snd ⁻¹' {s : Store p M | s.1 = emptyDb ∧ s.2.1 = initW π p P T y f}ᶜ)
      (entry π p P T y f m₀).matrix = 0 := by
  refine nonpos_iff_eq_zero.mp ((setup_mass_le π p P T y f m₀ hi _
    (Sp := {s | dw s = (emptyDb, hwEmpty X Z)})
    (init_supp (∅, m₀) (SubState.basis () : SubState U))
    {s : Store p M | s.1 = emptyDb ∧ s.2.1 = initW π p P T y f}ᶜ ∅ fun s hs s' he h' ↦
    h' ?_).trans_eq (diagMass_empty' _))
  have h : dw s' = (emptyDb, initW π p P T y f) := by
    rw [he, show dw s = (emptyDb, hwEmpty X Z) from hs, stamp_init]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

include hi in
theorem good_initW {s : Store p M} (h1 : s.1 = emptyDb) (h2 : s.2.1 = initW π p P T y f) :
    Good π p P T y f [none] s := by
  let _ := p.params
  have hw : s.2.1 = (stampOf π p P T y f none (emptyDb, hwEmpty X Z)).2 := h2
  have hd : s.1 = (stampOf π p P T y f none (emptyDb, hwEmpty X Z)).1 := by
    rw [h1, stamp_init]
  have he : Within (hwEmpty X Z) (full π p P T y f) :=
    ⟨fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h⟩
  refine ⟨?_, ?_, fun g hg c hc ↦ ?_⟩
  · rw [hw]
    exact within_stamp3 _ _ _ he
  · rw [hw, hd]
    refine free_stamp3 _ _ _ ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  · obtain rfl := List.mem_singleton.mp hg
    rw [hw]
    exact progOf_stamp3 _ _ _ hc (batchProgs_frozen π (material p P T) y f hi none c hc)

include hi in
/-- The entry state satisfies the invariant of batch `none`. -/
theorem entry_keeps :
    diagMass (Prod.snd ⁻¹' {s | Good π p P T y f [none] s}ᶜ) (entry π p P T y f m₀).matrix = 0 :=
  nonpos_iff_eq_zero.mp ((diagMass_mono (S := Prod.snd ⁻¹' {s | Good π p P T y f [none] s}ᶜ)
    (T := Prod.snd ⁻¹' {s : Store p M | s.1 = emptyDb ∧ s.2.1 = initW π p P T y f}ᶜ)
    (fun _ ha hb ↦ ha (good_initW π p P T y f hi hb.1 hb.2)) _).trans_eq
    (entry_supp π p P T y f m₀ hi))

end setup

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning.Deploy
