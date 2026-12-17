module

public import Proof.Qrpm.Multi.TailAsk
public import Proof.Qrpm.Multi.Entry
public import Proof.Qrpm.Multi.Deploy
public import Proof.Qrpm.Assembly.BookMove

@[expose] public section

/-!
# The tail of a user's signer in the joint machine

After the digest scan of a request of user `u` at the transcript `tr`, the joint machine runs the
lifted tail `liftRₙ u (realizeT (restrict w u) (Trial.contR …))` on the common store.

* `liftₙ_runStage`, `liftₙ_pubCont`, `liftR_contR`: the lifted tail is the publishing tail of the
  joint machine with the plan read through `u`'s lane (`liftPlan`), the call `ask π (liftMark u
  (us m))` (`liftₙ_ask`) and the lifted installation. Hence the generic statements on publishing
  tails apply at the joint coordinates and memories.
* `tail_branch_eq`, `tail_branch_eq_zero`, `tail_mass_eq`: on `Inv3 B t` for a registry `B` holding
  `u`'s honest trial cells, the tail is deterministic: one response, and at it the erased label
  moves by the scalar `moveR` of `u` (the stamp of the issued batch).
* `tail_charge`, `tail_sector`, `tail_noBot`, `tail_reads`: every program of the tail is a row of the
  shared register, so the tail keeps the triple sector and every database event of a registry off
  the shared register (in particular the page event of the global saved list), and no decompressed
  `⊥` appears.
* `stateJ_tail`: **the common book state through the tail**, the issued batch pushed at `u`, and
  `validJ_tail`: with the journals of the new page at `u`.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm.Pages

open Matrix IPFunctor leanSphincs.QuantumGame.Qrpm Paths Core Spec Private Stopped StaticWave
  StaticWave.Triple StaticWave.GraphSigner QuantumBridge Security Keyed Shared
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy GraphRuntime.Staged DeployTrial
open _root_.Quantum.Sponge hiding dw
open Qrom.Assembly.CommitRead (Returns AllCalls)
open Qrom.Assembly.Trial (Supp DSupp dsupp_noBot_iff)
open GraphRuntime.Staged.Pruning.Deploy (stampOf)
open scoped Classical ENNReal Kronecker ComplexOrder

variable {n : ℕ} {M : Type} [Fintype M] [DecidableEq M]

/-! ## The lifted publishing tail -/

section lift

variable [Params] (u : Fin n)

/-- A plan of user `u` read through its lane. -/
def liftPlan (plan : Plan (StaticWave.GraphSigner.Field Paths.Val)) :
    Plan (fun s : Coord n ↦ Field s) where
  initial := (lane u).fetch plan.initial
  messages i := (lane u).fetch (plan.messages i)
  opening a f := (lane u).fetch (plan.opening a f)

variable {B : QReg} {α β : Type}

theorem liftₙ_runStage
    (port : Input → QComp (Kit (StaticWave.GraphSigner.Field Paths.Val) M) B B HashOutput)
    (k : α → QComp (Kit (StaticWave.GraphSigner.Field Paths.Val) M) B B β) :
    ∀ q : Calls α, liftₙ u (runStage port k q) =
      runStage (fun x ↦ liftₙ u (port x)) (fun a ↦ liftₙ u (k a)) q
  | .pure _ => rfl
  | .call x r => by
    change liftₙ u ((port x).bind fun y ↦ runStage port k (r y)) = _
    rw [liftₙ, Lane.liftT_bind₂]
    exact congrArg _ (funext fun y ↦ liftₙ_runStage port k (r y))

/-- **The lifted publishing tail** is the publishing tail of the lifted plan, call and release. -/
theorem liftₙ_pubCont (plan : Plan (StaticWave.GraphSigner.Field Paths.Val)) (par : PublicParameter)
    (port : Input → QComp (Kit (StaticWave.GraphSigner.Field Paths.Val) M) B B HashOutput)
    (send : Option Signature → β)
    (release : Cell → Found → QComp (Kit (StaticWave.GraphSigner.Field Paths.Val) M) B B Unit)
    (wc : ℕ) (tr : List (Base × HashOutput)) :
    liftₙ u (Trial.pubCont plan par port send release wc tr) =
      Trial.pubCont (liftPlan u plan) par (fun x ↦ liftₙ u (port x)) send
        (fun a f ↦ liftₙ u (release a f)) wc tr := by
  unfold Trial.pubCont
  generalize accepted digestLands tr = o
  cases o with
  | none => rfl
  | some a =>
    dsimp only
    rw [liftₙ, Lane.liftT_next]
    refine congrArg _ (funext fun d' ↦ ?_)
    rw [← liftₙ, liftₙ_runStage]
    refine congrArg (fun K ↦ runStage _ K _) (funext fun answers ↦ ?_)
    generalize Completeness.allSome answers = o'
    cases o' with
    | none => rfl
    | some f =>
      dsimp only
      rw [liftₙ, Lane.liftT_bind₂]
      refine congrArg _ (funext fun _ ↦ ?_)
      rw [Lane.liftT_next]
      rfl

end lift

/-! ## The tail of a request -/

variable (π : Equiv.Perm (X × Z)) (p : Profile) (A : Fin n → Word) (w : @World p.params n)
  (t : SpongeKeys X Z) (us : Req → Mark M) (m : Req) (m₀ : Fin n → M) (u : Fin n) {D : QReg}

/-- The lifted tail of a request of `u` at the transcript `tr`. -/
noncomputable abbrev tailₙ (tr : List (Base × HashOutput)) : QComp (@Machineₙ p.params M n) D D Resp :=
  letI := p.params
  liftRₙ u (realizeT (restrict w u) (Trial.contR π p (A u) (table w u) us m tr (A := D)))

/-- The joint publishing tail of `u`. -/
noncomputable abbrev pubₙ (tr : List (Base × HashOutput)) :
    QComp (@Kitₙ p.params M n) D D Resp :=
  letI := p.params
  Trial.pubCont (liftPlan u (schedule p (A u) (table w u))) (material p (A u) (table w u)).P
    (ask π (liftMark u (us m)) D) (Option.map encSignature)
    (fun a g ↦ liftₙ u (install π p (A u) (table w u) D (some (a, g)))) (2^19) tr

/-- **The lifted tail is the joint publishing tail.** -/
theorem liftR_contR (tr : List (Base × HashOutput)) :
    tailₙ π p A w us m u (D := D) tr = letI := p.params; realizeT w (pubₙ π p A w us m u tr) := by
  let _ := p.params
  rw [tailₙ, ← realizeT_liftₙ]
  unfold Trial.contR
  rw [liftₙ_pubCont]
  simp only [liftₙ_ask]
  rfl

/-- The single response of the lifted tail. -/
noncomputable abbrev responseₙ (tr : List (Base × HashOutput)) : Resp :=
  letI := p.params
  response π t w (liftPlan u (schedule p (A u) (table w u))) (material p (A u) (table w u)).P
    (Option.map encSignature) (2^19) tr

/-- A registry inside another. -/
def RegLe (B B' : Triple.Registry X Z) : Prop :=
  B.1 ⊆ B'.1 ∧ B.2.1 ⊆ B'.2.1 ∧ B.2.2 ⊆ B'.2.2

theorem allCalls_mono {α : Type} {P Q : Input → Prop} (h : ∀ x, P x → Q x) :
    ∀ {x : Calls α}, AllCalls P x → AllCalls Q x
  | .pure _, _ => trivial
  | .call _ r, hx => ⟨h _ hx.1, fun y ↦ allCalls_mono h (x := r y) (hx.2 y)⟩

variable {π p A w t us m m₀ u} {B : Triple.Registry X Z}

/-- The trials of the joint tail are the trials of `u`'s world, in any registry holding `u`'s. -/
theorem allCalls_tail (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    (tr : List (Base × HashOutput)) :
    letI := p.params
    ∀ a, accepted digestLands tr = some a →
      AllCalls (InReg π t B) (trials (material p (A u) (table w u)).P
        (((liftPlan u (schedule p (A u) (table w u))).messages (ix a)).get w) a (2^19)) := by
  let _ := p.params
  intro a ha
  have e : ((liftPlan u (schedule p (A u) (table w u))).messages (ix a)).get w =
      ((schedule p (A u) (table w u)).messages (ix a)).get
        (Pruning.world p (table w u) (ys w u) (fs w)) := by
    rw [show (liftPlan u (schedule p (A u) (table w u))).messages (ix a) =
      (lane u).fetch ((schedule p (A u) (table w u)).messages (ix a)) from rfl, Lane.get_fetch,
      vals_lane, restrict_eq]
    rfl
  rw [e]
  exact allCalls_mono (fun x hx ↦ ⟨hsub.1 hx.1, hsub.2.1 hx.2.1, hsub.2.2 hx.2.2⟩)
    (allCalls_world π p (A u) (table w u) (ys w u) (fs w) t tr a ha)

local notation "Rt" => runtimeR (X := X) (Z := Z) ((∅ : Finset (@Coord p.params n)), m₀)

/-- **On the invariant the lifted tail is deterministic**, on every branch. -/
theorem tail_branch_eq (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    (tr : List (Base × HashOutput)) (ρ : Matrix (D × (Rt).D) (D × (Rt).D) ℂ) (hρ : Inv3 B t ρ)
    (r : Resp) :
    letI := p.params
    ((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).branch r ρ =
      ((Rt).run₂ .instruments (realizeT w (detCont π t (liftPlan u (schedule p (A u) (table w u)))
        (material p (A u) (table w u)).P (liftMark u (us m)) (Option.map encSignature)
        (fun a g ↦ liftₙ u (install π p (A u) (table w u) D (some (a, g)))) (2^19) tr))).branch
        r ρ := by
  let _ := p.params
  rw [liftR_contR]
  exact pubCont_branch_eq π t w _ B _ _ _ _ _ _ tr (allCalls_tail hsub tr) ρ hρ r

/-- **On the invariant the lifted tail has a single response.** -/
theorem tail_branch_eq_zero (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    (tr : List (Base × HashOutput)) (ρ : Matrix (D × (Rt).D) (D × (Rt).D) ℂ) (hρ : Inv3 B t ρ)
    {r : Resp} (hr : r ≠ responseₙ π p A w t u tr) :
    letI := p.params
    ((Rt).run₂ .instruments (tailₙ π p A w us m u (D := D) tr)).branch r ρ = 0 := by
  let _ := p.params
  rw [tail_branch_eq hsub tr ρ hρ r,
    returnsT_detCont π t w _ _ _ _ _ _ _ tr r hr, LinearMap.zero_apply]

/-- The move of the lifted tail is the scalar move of `u`. -/
theorem move_tail (tr : List (Base × HashOutput)) :
    letI := p.params
    move π t w (liftPlan u (schedule p (A u) (table w u))) (material p (A u) (table w u)).P (2^19)
        (fun a g ↦ stampOf π p (A u) (table w u) (ys w u) (fs w) (some (a, g))) tr =
      moveR π p (A u) (table w u) (ys w u) (fs w) t tr := by
  let _ := p.params
  have e : (liftPlan u (schedule p (A u) (table w u))).messages =
      fun i ↦ (lane u).fetch ((schedule p (A u) (table w u)).messages i) := rfl
  unfold move moveR move foundAt
  have hv : (lane u).vals w = Pruning.world p (table w u) (ys w u) (fs w) := by
    rw [vals_lane, restrict_eq]
    rfl
  simp only [e, Lane.get_fetch, hv]

/-- **At its response the lifted tail moves the erased label by `u`'s scalar move**, for every
event of the erased label and every state of the invariant. -/
theorem tail_mass_eq (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B) (tr : List (Base × HashOutput))
    (ρ : Matrix (D × (Rt).D) (D × (Rt).D) ℂ) (hρ0 : ρ.PosSemidef) (hρ : Inv3 B t ρ)
    (C : Set (DbReg X Z × Hw X Z)) :
    letI := p.params
    diagMass {q | eraseB B (dw q.2) ∈ C}
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).branch (responseₙ π p A w t u tr) ρ) =
    letI := p.params
    diagMass {q | moveR π p (A u) (table w u) (ys w u) (fs w) t tr (eraseB B (dw q.2)) ∈ C} ρ := by
  let _ := p.params
  have hrun : RunsB w ((∅ : Finset (@Coord p.params n)), m₀) B
      (detCont π t (liftPlan u (schedule p (A u) (table w u))) (material p (A u) (table w u)).P
        (liftMark u (us m)) (Option.map encSignature)
        (fun a g ↦ liftₙ u (install π p (A u) (table w u) D (some (a, g)))) (2^19) tr)
      (moveR π p (A u) (table w u) (ys w u) (fs w) t tr) := by
    rw [← move_tail]
    refine runsB_detCont π t w _ B _ _ _ _ _ _ _ (fun a g ↦ ?_) tr (allCalls_tail hsub tr)
    exact runsB_of_runs _ _ _ (runs_lift_install _ D (capAt_injective hi u) (some (a, g)))
      fun c ↦ eraseB_stamp3 _ _ _ c
  have h := hrun ρ hρ0 C
  rw [tsum_eq_single (responseₙ π p A w t u tr) fun r hr ↦ by
    rw [returnsT_detCont π t w _ _ _ _ _ _ _ tr r hr]
    erw [LinearMap.zero_apply]
    exact diagMass_zero _] at h
  rw [tail_branch_eq hsub tr ρ hρ]
  exact h

/-- The response of the lifted tail is the scalar response of `u`. -/
theorem responseₙ_eq (tr : List (Base × HashOutput)) :
    letI := p.params
    responseₙ π p A w t u tr = responseR π p (A u) (table w u) (ys w u) (fs w) t tr := by
  let _ := p.params
  have e : (liftPlan u (schedule p (A u) (table w u))).messages =
      fun i ↦ (lane u).fetch ((schedule p (A u) (table w u)).messages i) := rfl
  have e' : (liftPlan u (schedule p (A u) (table w u))).opening =
      fun a f ↦ (lane u).fetch ((schedule p (A u) (table w u)).opening a f) := rfl
  have hv : (lane u).vals w = Pruning.world p (table w u) (ys w u) (fs w) := by
    rw [vals_lane, restrict_eq]
    rfl
  unfold responseₙ responseR response foundAt
  simp only [e, e', Lane.get_fetch, hv]

/-! ## Charges -/

/-- **Every program of the lifted tail is a row of the shared register**: the tail is free in the
ledger charging programs on a registry off the shared register. -/
theorem tail_charge (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    {Bg : Triple.Registry X Z} (hoff : letI := p.params; OffW Bg (fullJ π p A (table w) (ys w) (fs w)))
    (tr : List (Base × HashOutput)) :
    IFreeM.IsChargeBound (tailₙ π p A w us m u (D := D) tr)
      (portCharge (progCharge (S := @Coord p.params n) (M := Fin n → M) (ProgOff Bg))) 0 := by
  let _ := p.params
  have hr : restrict w u = Pruning.world p (table w u) (ys w u) (fs w) := restrict_eq w u
  have hκ : (fun j ↦ progCharge (S := Coord n) (M := Fin n → M) (ProgOff Bg) ((lane u).recPort j)) =
      progCharge (S := Paths.Joint.Coord) (M := M) (ProgOff Bg) := by
    funext j
    rcases j with ((i | c) | c) | T
    · rfl
    · cases c <;> rfl
    · rfl
    · rfl
  show IFreeM.IsChargeBound (liftRₙ u (realizeT (restrict w u) _)) _ 0
  rw [hr]
  refine liftRₙ_cost u _ ?_
  rw [hκ]
  exact contR_free π p (A u) (table w u) (ys w u) (fs w) us m (capAt_injective hi u)
    (offW_full hoff hi u) tr

/-- **The lifted tail keeps the triple sector** of a registry off the shared register. -/
theorem tail_sector (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hoff : letI := p.params; OffW B (fullJ π p A (table w) (ys w) (fs w)))
    (tr : List (Base × HashOutput)) (ρ : Matrix (D × (Rt).D) (D × (Rt).D) ℂ)
    (hρ : MatrixMap.conj ((1 : Matrix D D ℂ) ⊗ₖ
      hwDecProj (secSet3 (Finset (@Coord p.params n) × (Fin n → M)) B t)) ρ = ρ) (r : Resp) :
    MatrixMap.conj ((1 : Matrix D D ℂ) ⊗ₖ
        hwDecProj (secSet3 (Finset (@Coord p.params n) × (Fin n → M)) B t))
        (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).branch r ρ) =
      ((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).branch r ρ := by
  have h := Sector.run₂_branch_conj_of_charge_zero LocalSig.Interp.instruments (Rt) _ _
    (runtimeR_step_comm_of_charge3 _ _ progCharge_off
      (secSet3 (Finset (@Coord p.params n) × (Fin n → M)) B t) (on_secEvent3 B t) (fun _ ↦ Iff.rfl))
    (tailₙ π p A w us m u (D := D) tr) (tail_charge hi hoff tr) r ρ
  exact h.symm.trans (congrArg _ hρ)

/-- **The lifted tail keeps the global grade up to its trial reads.** -/
theorem gradedJ_tail (tr : List (Base × HashOutput)) {g : ℕ} {ρ : SubState (D × (Rt).D)}
    (hg : letI := p.params; GradedJ π p A (table w) (ys w) (fs w) g ρ) (r : Resp) :
    letI := p.params
    GradedJ π p A (table w) (ys w) (fs w) (g + 3 * (numLayers * 2^19))
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post ρ r) := by
  let _ := p.params
  have hr : restrict w u = Pruning.world p (table w u) (ys w u) (fs w) := restrict_eq w u
  let Hh := Load.hwH (material p (A u) (table w u)) π (keys (fs w)).1 (keys (fs w)).2 (ys w u)
  let Hk := Load.hwK (material p (A u) (table w u)) (ys w u)
  let Hk' := Load.hwK' (material p (A u) (table w u)) π (keys (fs w)).1 (keys (fs w)).2 (ys w u)
  have hκ : (fun j ↦ FullPrior.fullCost (S := Coord n) (M := Fin n → M) Hh Hk Hk'
      ((lane u).recPort j)) = Pruning.cost π (material p (A u) (table w u)) (ys w u) (fs w) M := by
    funext j
    rcases j with ((i | c) | c) | T
    · rfl
    · cases c <;> rfl
    · rfl
    · rfl
  have hx : IFreeM.IsChargeBound (tailₙ π p A w us m u (D := D) tr)
      (portCharge (FullPrior.fullCost (S := Coord n) (M := Fin n → M) Hh Hk Hk'))
      (3 * (numLayers * 2^19)) := by
    show IFreeM.IsChargeBound (liftRₙ u (realizeT (restrict w u) _)) _ _
    rw [hr]
    refine liftRₙ_cost u _ ?_
    rw [hκ]
    exact _root_.leanSphincs.QuantumGame.Qrpm.Book.cont_charge π p (A u) (table w u) (ys w u) (fs w) us m tr D
  have cell {α : Type} [DecidableEq α] {E E' : Finset α} (h : E ⊆ E') (z : α) :
      Qrom.Assembly.PriorGrade.cellCost E' z ≤ Qrom.Assembly.PriorGrade.cellCost E z := by
    unfold Qrom.Assembly.PriorGrade.cellCost
    by_cases h2 : z ∈ E
    · simp only [h h2, ↓reduceIte, zero_le]
    · simp only [h2, ↓reduceIte]
      split_ifs <;> omega
  have sub {β : Type} [DecidableEq β] (F : Fin n → Finset β) :
      F u ⊆ Finset.univ.biUnion F := Finset.subset_biUnion_of_mem F (Finset.mem_univ u)
  have hc : ∀ i, FullPrior.fullCost (S := Coord n) (M := Fin n → M) (hwHJ π p A (table w) (ys w) (fs w))
      (hwKJ p A (table w) (ys w)) (hwK'J π p A (table w) (ys w) (fs w)) i ≤
      FullPrior.fullCost Hh Hk Hk' i := by
    rintro (((i | c) | c) | T)
    · exact le_rfl
    · exact le_rfl
    · cases c with
      | programH z v => exact cell (sub fun i ↦ Load.hwH (material p (A i) (table w i)) π
          (keys (fs w)).1 (keys (fs w)).2 (ys w i)) z
      | programK x v => exact cell (sub fun i ↦ Load.hwK (material p (A i) (table w i)) (ys w i)) x
      | programK' x v => exact cell (sub fun i ↦ Load.hwK' (material p (A i) (table w i)) π
          (keys (fs w)).1 (keys (fs w)).2 (ys w i)) x
    · exact le_rfl
  exact Cut.growth_run (Room.growth_mono (FullPrior.growth _ _ _ _) hc) hx hg r

/-! ## The common book state through the tail -/

/-- **The common book state through the tail of `u`**, the issued batch pushed at `u`. -/
theorem stateJ_tail (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hB : letI := p.params; OffW B (fullJ π p A (table w) (ys w) (fs w)))
    (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    {bs : Fin n → List (@Batch p.params)} {L : List Trial.Call}
    (hL : letI := p.params; OffW (Trial.pageReg π L) (fullJ π p A (table w) (ys w) (fs w)))
    (tr : List (Base × HashOutput)) {ρ : SubState (D × (Rt).D)}
    (h : letI := p.params; StateJ π p A (table w) (ys w) (fs w) t B bs L ρ) (r : Resp) :
    letI := p.params
    StateJ π p A (table w) (ys w) (fs w) t B
      (Function.update bs u (DeployTrial.push π p (A u) (table w u) (ys w u) (fs w) t (bs u) tr)) L
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post ρ r) := by
  let _ := p.params
  have hsafe : Supp {s | SafeJ π p A (table w) (ys w) (fs w)
      (Function.update bs u (DeployTrial.push π p (A u) (table w u) (ys w u) (fs w) t (bs u) tr))
        s.2.1} (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post ρ r).matrix := by
    by_cases hr : r = responseₙ π p A w t u tr
    · subst hr
      refine supp_of_diagMass (SubState.posSemidef _) ?_
      have e := tail_mass_eq (us := us) (m := m) hi hsub tr ρ.matrix ρ.posSemidef h.fixed
        {c | ¬ SafeJ π p A (table w) (ys w) (fs w)
          (Function.update bs u (DeployTrial.push π p (A u) (table w u) (ys w u) (fs w) t (bs u) tr))
          c.2}
      refine e.trans (diagMass_eq_zero_of_supp h.safe fun a ha hsafe ↦ ha ?_)
      exact safeJ_moveR hi u tr _ hsafe
    · intro i j hij
      exact absurd (by
        change (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).branch r ρ.matrix) i j = 0
        rw [tail_branch_eq_zero hsub tr ρ.matrix h.fixed hr]
        rfl) hij
  refine ⟨hsafe, ?_, ⟨tail_sector hi hB tr ρ.matrix h.fixed.1 r,
    hsafe.imp fun s hs ↦ hs.offW hB⟩, ?_⟩
  · exact (dsupp_noBot_iff _).mpr
      (TotalDB.runtimeR_run₂_post_decNoBot _ _ r ((dsupp_noBot_iff _).mp h.total))
  · exact Trial.dsupp_run3 _ (Trial.PageD π L) (Trial.on_pageEv π L) (fun _ ↦ Iff.rfl) _
      progCharge_off _ (tail_charge hi hL tr) r h.reads

theorem pages_of {C c s : ℕ} {L L' : List Trial.Call} {ρ₀ : SubState (D × (Rt).D)}
    (hroom : letI := p.params; RoomJ π p A (table w) (ys w) (fs w) C c (s + 1) L ρ₀)
    (hlen : L'.length ≤ L.length + limit p) : L'.length + s * limit p ≤ 2^87 := by
  have h := hroom.pages
  rw [Nat.succ_mul] at h
  omega

/-- **The book stays valid through the tail** for any journals `j'` whose installed batches are
those of `j` with the batch issued by the tail added at `u`. -/
theorem validJ_tail_to (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hB : letI := p.params; OffW B (fullJ π p A (table w) (ys w) (fs w)))
    (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    {C c s : ℕ} {j j' : Fin n → @Journal p.params} {L' : List Trial.Call}
    {l : Multi.Log n} {mo : Memo (Key n)} (tr : List (Base × HashOutput))
    {σ : SubState (D × (Rt).D)}
    (hb : letI := p.params; ∀ v g, g ∈ @batchesJ n p.params j' v ↔ g ∈ Function.update (@batchesJ n p.params j) u
      (DeployTrial.issued π p (A u) (table w u) (ys w u) (fs w) t tr :: @batchesJ n p.params j u) v)
    (hfit : letI := p.params; FitsJ π p A (table w) (ys w) t j' l mo)
    (hsav : letI := p.params; SavedJ π p A (table w) (ys w) (fs w) j' L')
    (hpages : L'.length + s * limit p ≤ 2^87) (g : ℕ) (hspace : g + c + Book.calls p (s + 1) ≤ C)
    (hσ : letI := p.params; StateJ π p A (table w) (ys w) (fs w) t B (@batchesJ n p.params j) L' σ)
    (hgσ : letI := p.params; GradedJ π p A (table w) (ys w) (fs w) (g + 3 * limit p) σ)
    (r : Resp) :
    letI := p.params
    ValidJ π p A (table w) (ys w) (fs w) t B C c j' l mo s
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post σ r) := by
  let _ := p.params
  have e : g + 3 * limit p + 3 * (numLayers * 2^19) = g + Book.calls p 1 := by
    unfold Book.calls
    ring
  refine ⟨hfit, L', hsav, ⟨hpages, g + Book.calls p 1, ?_, ?_⟩, ?_⟩
  · rw [calls_succ] at hspace
    omega
  · rw [← e]
    exact gradedJ_tail (us := us) (m := m) (m₀ := m₀) (u := u) tr hgσ r
  · refine (stateJ_tail hi hB hsub hsav.off tr hσ r).batches fun v g ↦ ?_
    rw [hb v g]
    by_cases hv : v = u
    · subst hv
      rw [Function.update_self, Function.update_self,
        DeployTrial.mem_push π p (A v) (table w v) (ys w v) (fs w) t (none_mem_batchesJ j v),
        List.mem_cons]
      exact or_comm
    · rw [Function.update_of_ne hv, Function.update_of_ne hv]

/-- **A fresh request keeps the book valid through the tail**, at every response: the journals with
the new page of `u`, the saved list grown by its visited calls, one attempt consumed. -/
theorem validJ_tail (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hB : letI := p.params; OffW B (fullJ π p A (table w) (ys w) (fs w)))
    (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    {C c s : ℕ} {j : Fin n → @Journal p.params} {L L' : List Trial.Call} (z : Word)
    {l : Multi.Log n} {mo : Memo (Key n)} (tr : List (Base × HashOutput))
    {ρ₀ σ : SubState (D × (Rt).D)}
    (hfit : letI := p.params; FitsJ π p A (table w) (ys w) t
      (pushAt j u (DeployTrial.page π p (A u) (table w u) (ys w u) (fs w) t m z tr)) l mo)
    (hsav : letI := p.params; SavedJ π p A (table w) (ys w) (fs w)
      (pushAt j u (DeployTrial.page π p (A u) (table w u) (ys w u) (fs w) t m z tr)) L')
    (hroom : letI := p.params; RoomJ π p A (table w) (ys w) (fs w) C c (s + 1) L ρ₀)
    (hlen : L'.length ≤ L.length + limit p)
    (hσ : letI := p.params; StateJ π p A (table w) (ys w) (fs w) t B (@batchesJ n p.params j) L' σ)
    (hg : letI := p.params; ∀ g, GradedJ π p A (table w) (ys w) (fs w) g ρ₀ →
      GradedJ π p A (table w) (ys w) (fs w) (g + 3 * limit p) σ) (r : Resp) :
    letI := p.params
    ValidJ π p A (table w) (ys w) (fs w) t B C c
      (pushAt j u (DeployTrial.page π p (A u) (table w u) (ys w u) (fs w) t m z tr)) l mo s
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post σ r) := by
  let _ := p.params
  obtain ⟨g, hspace, hgρ⟩ := hroom.space
  refine validJ_tail_to hi hB hsub tr (fun v g ↦ ?_) hfit hsav (pages_of hroom hlen) g hspace hσ
    (hg g hgρ) r
  rw [batchesJ_pushAt]
  rfl

/-- **A repeat with a saved page carrying the tail's batch keeps the book valid through the tail**:
the journals are unchanged. -/
theorem validJ_tail_repeat
    (hi : letI := p.params; Function.Injective (capJ π p A (table w) (ys w) (fs w)))
    (hB : letI := p.params; OffW B (fullJ π p A (table w) (ys w) (fs w)))
    (hsub : letI := p.params; RegLe (reg π p (A u) (table w u) (ys w u) t) B)
    {C c s : ℕ} {j : Fin n → @Journal p.params} {L L' : List Trial.Call}
    {l : Multi.Log n} {mo : Memo (Key n)} (tr : List (Base × HashOutput))
    {ρ₀ σ : SubState (D × (Rt).D)}
    (hmem : letI := p.params; ∃ pg ∈ (j u).pages,
      pg.batch = DeployTrial.issued π p (A u) (table w u) (ys w u) (fs w) t tr)
    (hfit : letI := p.params; FitsJ π p A (table w) (ys w) t j l mo)
    (hsav : letI := p.params; SavedJ π p A (table w) (ys w) (fs w) j L')
    (hroom : letI := p.params; RoomJ π p A (table w) (ys w) (fs w) C c (s + 1) L ρ₀)
    (hlen : L'.length ≤ L.length + limit p)
    (hσ : letI := p.params; StateJ π p A (table w) (ys w) (fs w) t B (@batchesJ n p.params j) L' σ)
    (hg : letI := p.params; ∀ g, GradedJ π p A (table w) (ys w) (fs w) g ρ₀ →
      GradedJ π p A (table w) (ys w) (fs w) (g + 3 * limit p) σ) (r : Resp) :
    letI := p.params
    ValidJ π p A (table w) (ys w) (fs w) t B C c j l mo s
      (((Rt).run₂ .instruments (tailₙ π p A w us m u tr)).post σ r) := by
  let _ := p.params
  obtain ⟨g, hspace, hgρ⟩ := hroom.space
  refine validJ_tail_to hi hB hsub tr (fun v g ↦ ?_) hfit hsav (pages_of hroom hlen) g hspace hσ
    (hg g hgρ) r
  by_cases hv : v = u
  · subst hv
    rw [Function.update_self, List.mem_cons]
    obtain ⟨pg, hpg, he⟩ := hmem
    have hin : DeployTrial.issued π p (A v) (table w v) (ys w v) (fs w) t tr ∈ batchesJ j v :=
      he ▸ List.mem_append_left _ (List.mem_map_of_mem hpg)
    exact ⟨Or.inr, fun h ↦ h.elim (fun e ↦ e ▸ hin) id⟩
  · rw [Function.update_of_ne hv]

end leanSphincs.QuantumGame.Multi.Qrpm.Pages
