module

public import Proof.Qrpm.Multi.Factor
public import Proof.Qrpm.Multi.BookState
public import Proof.Qrpm.Multi.Registry
public import Proof.Qrpm.Assembly.DeployPaths
public import Proof.Qrpm.Assembly.BookEntry
public import Proof.Qrpm.Assembly.FixedSplitCore
public import Proof.Qrom.Multi.Sequence
public import Proof.Quantum.Multi.Population

@[expose] public section

/-!
# The compressed sector entry of the joint book

The setups of all users run in one machine (`setupPrefix`). A lifted stage of user `i` moves the
label `(databases, hardwired cells)` of the common register exactly as the scalar stage
(`runs_lift_openRound`, `runs_lift_openThrough`, `runs_lift_emit`, `runs_lift_install`): the lift
changes records and inner memories only, a program port programs the same physical cell. Hence the
setup of user `i` stamps the shared frozen register on its setup cells (`moves_lift_setup`), and
the setup of all users, in order, gives the shared setup register `initJ` on empty databases
(`moves_setupPrefix`, `entryAt_supp`).

The entry of the book is the joint setup state cut by the **one** static trial sector of the
global registry `gReg` (`startJ`):

* `startJ_support`: register `initJ`, every database empty off the registry; `startJ_onRegistry`
  in diagonal form.
* `startJ_fixed` (the sector cut is idempotent), `startJ_total` (no decompressed `⊥`),
  `startJ_graded` (global grade at most the registry size, `≤ 3 n 2^50`).
* `validJ_startJ`, `validJ_startJ_budget`: the valid book of the common store at the empty journals,
  log and memo.
* `decNoBot_entryAt`: the joint setup state has no decompressed `⊥`.
-/

open Matrix
open scoped ENNReal Kronecker

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Core _root_.leanSphincs.QuantumGame.Qrpm.GraphLabels
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumBridge
  _root_.leanSphincs.Spec _root_.leanSphincs.Security
  _root_.Quantum _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly
  IPFunctor Private Stopped
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.Deploy (Runs MovesR Moves runs_reveal runs_next runs_pure runs_prog runs_batch
  Runs.congr init_supp dw listEff listEff_append foldl_listEff listEff_eq_stamp3 stamp3
  diagMass_empty')
open Pruning.Deploy (roundProgs pathProgs batchProgs batchProgs_frozen emptyDb stampOf full)
open Qrom.Assembly.Trial (Supp DSupp)
open GraphSigner (Fetch boundary batch Batch)
open scoped Classical

/-! ## Lifted stages move the label as the scalar stages -/

section runs

variable [Params] {n : ℕ} {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (mat : Mat) (w : World n) (i : Fin n) (m₀ : Finset (Coord n) × (Fin n → M)) {B : QReg}
  {α : Type}

/-- **A lifted structural round** programs the same three cells as the scalar round. -/
theorem runs_lift_openRound (r : Round) (k : X × Z → QComp (Joint.Circuit M) B B α)
    (G : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (hk : Runs w m₀ (liftₙ i (k (ys w i r, capAt mat π (ys w i) (fs w) r))) G) :
    Runs w m₀ (liftₙ i (Joint.openRound π r
      (entr mat π (keys (fs w)).1 (keys (fs w)).2 (ys w i) r.1.1 r.1.2.val) k))
      fun c ↦ G (listEff (roundProgs π mat (ys w i) (fs w) r) c) := by
  unfold Joint.openRound Joint.peek
  simp only [liftₙ, Lane.liftT_revealThen, Lane.liftT_progThen]
  refine runs_reveal _ _ _ fun _ ↦ runs_reveal _ _ _ fun _ ↦ runs_reveal _ _ _ fun _ ↦ ?_
  exact Runs.congr _ _ (runs_prog _ _ _ trivial (runs_prog _ _ _ trivial
    (runs_prog _ _ _ trivial hk))) fun _ ↦ rfl

/-- **A lifted path** programs the rounds of the scalar path, in order. -/
theorem runs_lift_openThrough (s : Position) (j : ℕ) (hj : j < nBlk s)
    (k : X × Z → QComp (Joint.Circuit M) B B α) (G : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z)
    (hk : Runs w m₀ (liftₙ i (k (ys w i (atBlock s j hj),
      capAt mat π (ys w i) (fs w) (atBlock s j hj)))) G) :
    Runs w m₀ (liftₙ i (Joint.openThrough π s (bl mat (ys w i) s) j hj k))
      fun c ↦ G (listEff (pathProgs π mat (ys w i) (fs w) s j hj) c) := by
  induction j generalizing k G with
  | zero => exact runs_lift_openRound π mat w i m₀ (atBlock s 0 hj) k G hk
  | succ j ih =>
    rw [Joint.openThrough]
    refine Runs.congr _ _ (ih (by omega) _
      (fun c ↦ G (listEff (roundProgs π mat (ys w i) (fs w) (atBlock s (j + 1) hj)) c)) ?_)
      fun c ↦ by rw [pathProgs, listEff_append]
    have he : ys w i (atBlock s j (by omega)) = yAt (ys w i) s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [he]
    exact runs_lift_openRound π mat w i m₀ (atBlock s (j + 1) hj) k G hk

/-- The lift of a batch is the batch of the lifts. -/
theorem liftₙ_batch {ι : Type} (e : ι → QComp (Kit (GraphSigner.Field Val) M) B B Unit)
    (l : List ι) : liftₙ i (batch e l) = batch (fun s ↦ liftₙ i (e s)) l := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [batch, batch, liftₙ_bind, ih]

/-- **A lifted disclosure** with no further instruction keeps the label. -/
theorem runs_lift_tick {γ : Type} (f : Fetch (GraphSigner.Field Val) γ) :
    Runs w m₀ (liftₙ i (f.next fun _ ↦ QuantumComp₂.pure () :
      QComp (Kit (GraphSigner.Field Val) M) B B Unit)) id := by
  rw [liftₙ_next]
  exact runs_next _ _ _ (runs_pure _ _ ())

end runs

section install

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n) (i : Fin n)
  (m₀ : Finset (@Coord p.params n) × (Fin n → M)) (B : QReg)

/-- **A lifted emission** programs the full path of its row. -/
theorem runs_lift_emit (s : @Position p.params) :
    letI := p.params
    Runs w m₀ (liftₙ i (emit (M := M) π p (A i) (table w i) B s))
      (listEff (pathProgs π (material p (A i) (table w i)) (ys w i) (fs w) s (nBlk s - 1)
        (by have := nBlk_pos s; omega))) := by
  let _ := p.params
  dsimp only [emit]
  rw [liftₙ_next]
  refine runs_next _ _ _ ?_
  rw [get_fetch_lane, restrict_eq]
  change Runs w m₀ (liftₙ i (Joint.openThrough π s (blocks
    (((reader p (A i) (table w i)).payload (material p (A i) (table w i)).P s).get
      (GraphSigner.assign (V := Val) (assignment (ys w i) (fs w)) (table w i))))
      (nBlk s - 1) _ fun _ ↦ QuantumComp₂.pure ())) _
  rw [payload_eq p (A i) (table w i) (ys w i) (fs w) s]
  exact Runs.congr _ _ (runs_lift_openThrough π _ w i m₀ s _ _
    (fun _ ↦ QuantumComp₂.pure ()) id (runs_pure _ _ ())) fun _ ↦ rfl

variable {π p A w i} in
/-- **A lifted installation** stamps the user's frozen register on the cells of its batch. -/
theorem runs_lift_install
    (hi : letI := p.params
      Function.Injective (capAt (material p (A i) (table w i)) π (ys w i) (fs w)))
    (g : @Batch p.params) :
    letI := p.params
    Runs w m₀ (liftₙ i (install (M := M) π p (A i) (table w i) B g))
      (stampOf π p (A i) (table w i) (ys w i) (fs w) g) := by
  let _ := p.params
  dsimp only [install]
  rw [liftₙ_batch]
  exact Runs.congr _ _ (runs_batch _ m₀ _ (fun s ↦ runs_lift_emit π p A w i m₀ B s) (pathRows g))
    fun c ↦ (foldl_listEff _ _ c).trans (listEff_eq_stamp3 _ _
      (batchProgs_frozen π (material p (A i) (table w i)) (ys w i) (fs w) hi g) c)

/-- One user's setup stage: boundary, installation of the empty batch, root. -/
noncomputable def setupStage (P : Word) (T : Table) : QComp (Kit (@Values p.params) M) U U Unit :=
  letI := p.params
  ((boundary Val).next (fun _ ↦ QuantumComp₂.pure ()) :
    QComp (Kit (@Values p.params) M) U U Unit).bind fun _ ↦
      (install π p P T U none).bind fun _ ↦
        ((schedule p P T).initial.next fun _ ↦ QuantumComp₂.pure () :
          QComp (Kit (@Values p.params) M) U U Unit)

/-- The realized scalar setup is the realized setup stage. -/
theorem realizeT_setupStage (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey) :
    realizeT (GraphSigner.assign (V := @Val p.params) (@assignment p.params y f) T)
      (setupStage (M := M) π p P T) = Pruning.setup π p P T y f M := by
  let _ := p.params
  unfold setupStage Pruning.setup
  erw [realizeT_bind₂]
  refine congrArg (QuantumComp₂.bind _) (funext fun _ ↦ ?_)
  erw [realizeT_bind₂]
  rfl

variable {π p A w i} in
/-- **The setup of user `i` in its lane** stamps its frozen register on the setup cells. -/
theorem moves_lift_setup
    (hi : letI := p.params
      Function.Injective (capAt (material p (A i) (table w i)) π (ys w i) (fs w))) :
    letI := p.params
    MovesR m₀ ((runtimeR m₀).run₂ .instruments
      (liftRₙ i (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M)))
      (stampOf π p (A i) (table w i) (ys w i) (fs w) none) := by
  let _ := p.params
  have e : liftRₙ i (Pruning.setup π p (A i) (table w i) (ys w i) (fs w) M) =
      realizeT w (liftₙ i (setupStage π p (A i) (table w i))) := by
    rw [realizeT_liftₙ, restrict_eq, realizeT_setupStage]
  rw [e]
  change Runs w m₀ (liftₙ i (setupStage π p (A i) (table w i))) _
  dsimp only [setupStage]
  rw [liftₙ_bind]
  refine Runs.congr _ _ ((runs_lift_tick w i m₀ _).bind w m₀
    (g' := stampOf π p (A i) (table w i) (ys w i) (fs w) none) fun _ ↦ ?_) fun _ ↦ rfl
  rw [liftₙ_bind]
  exact Runs.congr _ _ ((runs_lift_install m₀ U hi none).bind w m₀ fun _ ↦
    runs_lift_tick w i m₀ _) fun _ ↦ rfl

end install

/-! ## The setups of all users -/

section users

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M)

/-- **Users in order**: the label moves of the users' realized stages compose. -/
theorem moves_seqUnit : ∀ {k : ℕ} {f : Fin k → QComp (recHwSpec X Z S M) U U Unit}
    {G : Fin k → DbReg X Z × Hw X Z → DbReg X Z × Hw X Z},
    (∀ j, MovesR m₀ ((runtimeR m₀).run₂ .instruments (f j)) (G j)) →
      MovesR m₀ ((runtimeR m₀).run₂ .instruments (Multi.Shared.seqUnit k f))
        fun c ↦ (List.finRange k).foldl (fun c j ↦ G j c) c
  | 0, _, G, _ => by
    have e : (fun c ↦ (List.finRange 0).foldl (fun c j ↦ G j c) c) = id := by
      funext c
      simp
    rw [e, Multi.Shared.seqUnit]
    erw [QuantumRuntime.run₂_pure]
    exact Qrom.Assembly.Deploy.moves_pure _ ()
  | k + 1, f, G, h => by
    have e : (fun c ↦ (List.finRange (k + 1)).foldl (fun c j ↦ G j c) c) =
        (fun c ↦ (List.finRange k).foldl (fun c j ↦ G j.succ c) c) ∘ G 0 := by
      funext c
      simp only [Function.comp, List.finRange_succ, List.foldl_cons, List.foldl_map]
    rw [e, Multi.Shared.seqUnit]
    erw [QuantumRuntime.run₂_bind]
    exact Moves.bind (h 0) fun _ ↦ moves_seqUnit (f := fun j ↦ f j.succ) fun j ↦ h j.succ

end users

section entry

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (w : @World p.params n) (m₀ : Fin n → M)

variable {π p A w} in
/-- **The setups of all users** stamp the shared frozen register on every user's setup cells. -/
theorem moves_setupPrefix
    (hi : letI := p.params; Function.Injective (Pages.capJ π p A (table w) (ys w) (fs w))) :
    letI := p.params
    MovesR ((∅ : Finset (Coord n)), m₀) ((oracleₙ p m₀).run₂ .instruments
      (setupPrefix π p A w))
      (Pages.stampSetups π p A (table w) (ys w) (fs w) (List.finRange n)) := by
  let _ := p.params
  exact moves_seqUnit ((∅ : Finset (Coord n)), m₀) fun i ↦
    moves_lift_setup ((∅ : Finset (Coord n)), m₀) (Pages.capAt_injective hi i)

variable {π p A w} in
/-- **The joint setup state**: empty databases, the shared setup register `initJ`. -/
theorem entryAt_supp
    (hi : letI := p.params; Function.Injective (Pages.capJ π p A (table w) (ys w) (fs w))) :
    letI := p.params
    diagMass (Prod.snd ⁻¹' {s : @Storeₙ p.params M n | s.1 = emptyDb ∧
      s.2.1 = Pages.initJ π p A (table w) (ys w) (fs w)}ᶜ) (entryAt π p A w m₀).matrix = 0 := by
  let _ := p.params
  refine nonpos_iff_eq_zero.mp (((moves_setupPrefix m₀ hi).mass_le
    ((SubState.basis () : SubState U).prod (oracleₙ p m₀).init).posSemidef ()
    (Sp := Prod.snd ⁻¹' {s | dw s = (emptyDb, hwEmpty X Z)})
    (Bp := ∅) (init_supp ((∅ : Finset (Coord n)), m₀) (SubState.basis () : SubState U))
    (Prod.snd ⁻¹' {s : @Storeₙ p.params M n | s.1 = emptyDb ∧
      s.2.1 = Pages.initJ π p A (table w) (ys w) (fs w)}ᶜ)
      fun a ha q he hq ↦ hq ?_).trans_eq (diagMass_empty' _))
  have he' : dw q.2 = Pages.stampSetups π p A (table w) (ys w) (fs w) (List.finRange n)
      (dw a.2) := he
  have h : dw q.2 = (emptyDb, Pages.initJ π p A (table w) (ys w) (fs w)) := by
    rw [he', show dw a.2 = (emptyDb, hwEmpty X Z) from ha,
      Pages.stampSetups_eq hi (fun i ↦ List.mem_finRange i)]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **The joint setup state has no decompressed `⊥`.** -/
theorem decNoBot_entryAt : TotalDB.DecNoBot (entryAt (M := M) π p A w m₀).matrix := by
  let _ := p.params
  exact FixedSplit.decNoBot_after_init (∅, m₀) (setupPrefix π p A w) (SubState.basis ())

end entry

/-! ## The sector entry -/

section start

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) {n : ℕ}
  (A : Fin n → Word) (T : Fin n → Table) (y : Fin n → @Round p.params → X) (f : JointKey)
  (t : SpongeKeys X Z) (m₀ : Fin n → M)

/-- The global trial registry of the actual materials. -/
noncomputable abbrev regJ : Triple.Registry X Z :=
  letI := p.params
  gReg (mats p A T) y π t

/-- **The entry of the joint book**: the joint setup state cut by the one static trial sector of
the global registry. -/
noncomputable def startJ : SubState (U × @Storeₙ p.params M n) :=
  letI := p.params
  Sector.ecut (Triple.secSet3 (Finset (@Coord p.params n) × (Fin n → M)) (regJ π p A T y t) t)
    (entryAt π p A (assign T y f) m₀)

variable {π p A T y f t m₀}

/-- **The states of the entry**: register `initJ`, every database empty off the registry. -/
theorem startJ_support (hi : Function.Injective (Pages.capJ π p A T y f)) :
    Supp {s : @Storeₙ p.params M n | s.2.1 = Pages.initJ π p A T y f ∧
      (∀ z ∉ (regJ π p A T y t).1, s.1.1 z = none) ∧
      (∀ x ∉ (regJ π p A T y t).2.1, s.1.2.1 x = none) ∧
      ∀ x ∉ (regJ π p A T y t).2.2, s.1.2.2 x = none} (startJ π p A T y f t m₀).matrix := by
  let _ := p.params
  have hi' : Function.Injective (Pages.capJ π p A (table (assign T y f)) (ys (assign T y f))
      (fs (assign T y f))) := by
    rwa [table_assign]
  have h0 := entryAt_supp (M := M) m₀ hi'
  rw [table_assign] at h0
  refine Cut.support_conj (L := (1 : Matrix U U ℂ) ⊗ₖ hwDecProj (Triple.secSet3
    (Finset (@Coord p.params n) × (Fin n → M)) (regJ π p A T y t) t))
    (Cut.support_of_mass (q := Prod.snd) (entryAt π p A (assign T y f) m₀).posSemidef h0) ?_
  intro a b hab hb
  have hag := (Triple.keepsOff_hwDecProj_on (Triple.on_secEvent3 _ t) _ (fun _ ↦ Iff.rfl)
    a b hab).2
  have e : ∀ {K V : Type} (D : Database K V) (z : K), D = Database.empty → D z = none :=
    fun D z hD ↦ by rw [hD]; rfl
  refine ⟨(congrArg Prod.fst hag.2.2.2).trans hb.2, fun z hz ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [hag.1 z hz]; exact e _ z (congrArg Prod.fst hb.1)
  · rw [hag.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.1) hb.1)
  · rw [hag.2.2.1 x hx]; exact e _ x (congrArg (fun D ↦ D.2.2) hb.1)

/-- **The live databases of the entry are on the registry**, pointwise on the diagonal. -/
theorem startJ_onRegistry (hi : Function.Injective (Pages.capJ π p A T y f))
    (a : U × @Storeₙ p.params M n) (ha : (startJ π p A T y f t m₀).matrix a a ≠ 0) :
    letI := p.params
    (∀ z, (a.2.1.1 z).isSome → z ∈ gCaps (mats p A T) y π t.2.1 t.2.2) ∧
      (∀ x, (a.2.1.2.1 x).isSome → x ∈ gRates (mats p A T) y) ∧
      ∀ x, (a.2.1.2.2 x).isSome → x ∈ gXis (mats p A T) y π t.2.1 := by
  let _ := p.params
  obtain ⟨-, h1, h2, h3⟩ := (startJ_support (M := M) (t := t) (m₀ := m₀) hi a a ha).1
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> by_contra hn
  · rw [h1 z hn] at hz; exact Bool.false_ne_true hz
  · rw [h2 x hn] at hx; exact Bool.false_ne_true hx
  · rw [h3 x hn] at hx; exact Bool.false_ne_true hx

/-- **The sector cut of the entry is fixed** by the sector projection. -/
theorem startJ_fixed :
    MatrixMap.conj ((1 : Matrix U U ℂ) ⊗ₖ hwDecProj (Triple.secSet3
      (Finset (@Coord p.params n) × (Fin n → M)) (regJ π p A T y t) t))
      (startJ π p A T y f t m₀).matrix = (startJ π p A T y f t m₀).matrix := by
  let _ := p.params
  change MatrixMap.conj _ (Sector.ecut _ _).matrix = (Sector.ecut _ _).matrix
  rw [Sector.ecut_matrix, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    Sector.one_kron_hwDecProj_idem]

/-- **No decompressed `⊥` at the entry.** -/
theorem startJ_total :
    DSupp {s : @Storeₙ p.params M n | NoBotDb s.1} (startJ π p A T y f t m₀).matrix := by
  let _ := p.params
  unfold DSupp Qrom.Assembly.Trial.Supp Qrom.Assembly.Trial.dec
  rw [MatrixMap.amplifyLeft_conj]
  exact TotalDB.decNoBot_ecut _ (decNoBot_entryAt π p A (assign T y f) m₀)

/-- A database without cells off `E` has grade `0` off `E`. -/
theorem dbGrade_eq_zero {K V : Type} [Fintype K] [DecidableEq K] {D : Database K V} {E : Finset K}
    (h : ∀ z, (D z).isSome → z ∈ E) : Grades.dbGrade E D = 0 :=
  Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr fun z hz ↦
    h z (Finset.mem_filter.mp hz).2)

/-- **The shared setup register is structural**: no hardwired cell off the forest. -/
theorem hwGrade_initJ :
    FullPrior.hwGrade (Pages.hwHJ π p A T y f) (Pages.hwKJ p A T y) (Pages.hwK'J π p A T y f)
      (Pages.initJ π p A T y f) = 0 := by
  let _ := p.params
  unfold FullPrior.hwGrade
  rw [dbGrade_eq_zero, dbGrade_eq_zero, dbGrade_eq_zero]
  · intro x hx
    simp only [Pages.initJ] at hx
    split_ifs at hx with hc
    case neg => simp at hx
    obtain ⟨j, hj⟩ : ∃ j, ((full π p (A j) (T j) (y j) f).2.2 x).isSome := by
      simp only [Pages.fullJ] at hx
      split_ifs at hx with h'
      · exact h'
      · simp at hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨r, hr, -⟩ := Joint.frozen_k'_witness (material p (A j) (T j)) π (y j) f hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨r,
      Finset.mem_univ _, hr⟩⟩
  · intro x hx
    simp only [Pages.initJ] at hx
    split_ifs at hx with hc
    case neg => simp at hx
    obtain ⟨j, hj⟩ : ∃ j, ((full π p (A j) (T j) (y j) f).2.1 x).isSome := by
      simp only [Pages.fullJ] at hx
      split_ifs at hx with h'
      · exact h'
      · simp at hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨r, hr, -⟩ := Joint.frozen_k_witness (material p (A j) (T j)) π (y j) f hv
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨r,
      Finset.mem_univ _, hr⟩⟩
  · intro z hz
    simp only [Pages.initJ] at hz
    split_ifs at hz with hc
    case neg => simp at hz
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hz
    obtain ⟨q, hq, -⟩ := Pages.fullJ_h_witness hv
    exact Finset.mem_biUnion.mpr ⟨q.1, Finset.mem_univ _, Finset.mem_image.mpr ⟨q.2,
      Finset.mem_univ _, hq⟩⟩

/-- **The entry has global grade at most the registry size.** -/
theorem startJ_graded (hi : Function.Injective (Pages.capJ π p A T y f)) :
    Pages.GradedJ π p A T y f ((regJ π p A T y t).1.card + (regJ π p A T y t).2.1.card +
      (regJ π p A T y t).2.2.card) (startJ π p A T y f t m₀) := by
  let _ := p.params
  refine (startJ_support (M := M) (t := t) (m₀ := m₀) hi).imp fun s ⟨hw, h1, h2, h3⟩ ↦ ?_
  change FullPrior.regGrade s.2.1 + FullPrior.hwGrade _ _ _ s.2.2.1 ≤ _
  rw [hw, hwGrade_initJ, Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add (Book.dbGrade_le_of_off h1) (Book.dbGrade_le_of_off h2))
    (Book.dbGrade_le_of_off h3)

/-- The global registry has at most `3 n 2^50` cells. -/
theorem card_regJ_le :
    (regJ π p A T y t).1.card + (regJ π p A T y t).2.1.card + (regJ π p A T y t).2.2.card ≤
      3 * (n * 2^50) := by
  let _ := p.params
  have ht := card_gTrials_le (n := n) (Qrom.Assembly.Commit.keyBound_profile_le p)
  have h1 := card_gCaps_le (M := mats p A T) (y := y) π t.2.1 t.2.2
  have h2 := card_gRates_le (M := mats p A T) (y := y)
  have h3 := card_gXis_le (M := mats p A T) (y := y) π t.2.1
  change (gCaps (mats p A T) y π t.2.1 t.2.2).card + (gRates (mats p A T) y).card +
    (gXis (mats p A T) y π t.2.1).card ≤ _
  omega

/-- **The valid book after the setup of all users**, every journal, the log and the memo empty,
under the ceiling `C` with `c` further calls and `s` attempts. -/
theorem validJ_startJ (hi : Function.Injective (Pages.capJ π p A T y f))
    (hB : DeployTrial.OffW (regJ π p A T y t) (Pages.fullJ π p A T y f)) {C c s : ℕ}
    (hC : (regJ π p A T y t).1.card + (regJ π p A T y t).2.1.card + (regJ π p A T y t).2.2.card +
      c + Book.calls p s ≤ C) (hs : s * limit p ≤ 2^87) :
    Pages.ValidJ π p A T y f t (regJ π p A T y t) C c (fun _ ↦ @Journal.start p.params) []
      (fun _ ↦ none) s (startJ π p A T y f t m₀) :=
  Pages.validJ_start hi hB ((startJ_support hi).imp fun _ h ↦ h.1) startJ_fixed startJ_total
    (startJ_graded hi) hC hs

/-- **The valid book with the global budget**: ceiling `2^155`, `6 P q` physical calls for
`P q ≤ 2^151`, and the capped attempts of `n ≤ 2^40` users. -/
theorem validJ_startJ_budget (hi : Function.Injective (Pages.capJ π p A T y f))
    (hB : DeployTrial.OffW (regJ π p A T y t) (Pages.fullJ π p A T y f)) (hn : n ≤ 2^40)
    {P q B : ℕ} (hPq : P * q ≤ 2^151) :
    Pages.ValidJ π p A T y f t (regJ π p A T y t) (2^155) (6 * P * q)
      (fun _ ↦ @Journal.start p.params) [] (fun _ ↦ none) (Multi.attempts p n B)
      (startJ π p A T y f t m₀) := by
  have ha : Multi.attempts p n B ≤ n * 2^27 := min_le_right _ _
  have hm : (regJ π p A T y t).1.card + (regJ π p A T y t).2.1.card +
      (regJ π p A T y t).2.2.card ≤ 2^92 :=
    card_regJ_le.trans (by have := Nat.mul_le_mul_right (2^50) hn; omega)
  have hs : Multi.attempts p n B ≤ 2^67 :=
    ha.trans ((Nat.mul_le_mul_right _ hn).trans_eq (by norm_num))
  refine validJ_startJ hi hB (Pages.room_arithJ (p := p) hm ?_ hs) (Pages.pages_start hs)
  rw [Nat.mul_assoc]
  omega

end start

end leanSphincs.QuantumGame.Multi.Qrpm
