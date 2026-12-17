module

public import Proof.Qrpm.Assembly.DeployTrialStart
public import Proof.Qrpm.Assembly.InstallCost
public import Proof.Qrpm.Assembly.RepeatPage
public import Proof.Qrom.Assembly.TrialKeep
public import Proof.Quantum.StaticWave.TripleProj
public import Proof.Qrom.Assembly.KeepBook

@[expose] public section

/-!
# The safe hardwired registers, and what the signer's tail keeps

**Safe registers** (`SafeW bs W`, `Safe bs s`): the hardwired cells are inside the full frozen
register, the rows of every installed batch of `bs` are hardwired, and an `h` cell at the capacity
of a round is hardwired only if that round's position is a row of an installed batch. No contact
condition on the live databases. `safeW_initW` (after setup, batches `[none]`) and `safeW_stamp`
(every stamp of a batch `g`, batches `g :: bs`) build them, for injective capacities.

The tail `Trial.contR` on a state of the invariant `Inv3` (`DeployTrialSign`):

* `contR_safe`, `contR_dsupp_safe`: safe registers stay safe, the issued batch, if any, pushed
  (`issued`, `push`);
* `contR_charge`: every program port of the realized tail, on every path, is a program of a row of
  the full frozen register; hence for a registry `B` off the frozen register, every decompressed
  database event on `B` is kept (`contR_dsupp_db`), and so is the triple sector (`contR_sector`);
* `contR_inv3`: the invariant is kept, for safe states and the trial registry off the frozen rows;
* `contR_noBot`: no empty decompressed cell appears.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning.Deploy

open Paths Core Spec Private Stopped StaticWave StaticWave.GraphSigner QuantumBridge Security
  Security.Graph Concrete _root_.Quantum _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
  Qrom.Assembly.Deploy
open _root_.Quantum.Sponge hiding dw
open scoped Classical

/-! ## The `h` cells of a batch -/

section cells

theorem cellsH_append {X Z : Type} (l₁ l₂ : List (HwProg X Z)) :
    cellsH (l₁ ++ l₂) = cellsH l₁ ++ cellsH l₂ := by
  induction l₁ with
  | nil => rfl
  | cons c l ih => cases c <;> simp [cellsH, ih]

variable [Params] (π : Equiv.Perm (X × Z)) (mat : Mat) (y : Round → X) (f : JointKey)

theorem cellsH_roundProgs (r : Round) : cellsH (roundProgs π mat y f r) = [capAt mat π y f r] :=
  rfl

theorem mem_cellsH_pathProgs (s : Position) {z : Z} :
    ∀ (j : ℕ) (hj : j < nBlk s), z ∈ cellsH (pathProgs π mat y f s j hj) →
      ∃ r : Round, r.1.1 = s ∧ z = capAt mat π y f r
  | 0, hj, h => by
    rw [pathProgs, cellsH_roundProgs, List.mem_singleton] at h
    exact ⟨atBlock s 0 hj, rfl, h⟩
  | j + 1, hj, h => by
    rw [pathProgs, cellsH_append, List.mem_append, cellsH_roundProgs, List.mem_singleton] at h
    rcases h with h | h
    · exact mem_cellsH_pathProgs s j (by omega) h
    · exact ⟨atBlock s (j + 1) hj, rfl, h⟩

/-- **The `h` cells of a batch are the capacities of the rounds of its rows.** -/
theorem mem_cellsH_batchProgs {g : Batch} {z : Z} (h : z ∈ cellsH (batchProgs π mat y f g)) :
    ∃ s ∈ pathRows g, ∃ r : Round, r.1.1 = s ∧ z = capAt mat π y f r := by
  unfold batchProgs at h
  generalize pathRows g = l at h ⊢
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons s l ih =>
    rw [List.flatMap_cons, cellsH_append, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨r, hr, e⟩ := mem_cellsH_pathProgs π mat y f s _ _ h
      exact ⟨s, List.mem_cons_self, r, hr, e⟩
    · obtain ⟨s', hs', r, hr, e⟩ := ih h
      exact ⟨s', List.mem_cons_of_mem _ hs', r, hr, e⟩

end cells

/-! ## Safe registers -/

section safe

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey)

/-- **A safe hardwired register** for the installed batches `bs`: inside the full frozen register,
the rows of every installed batch hardwired, and the `h` cell at the capacity of a round hardwired
only if its position is a row of an installed batch. -/
def SafeW (bs : List (@Batch p.params)) (W : Hw X Z) : Prop :=
  letI := p.params
  Within W (full π p P T y f) ∧
    (∀ g ∈ bs, ∀ c ∈ batchProgs π (material p P T) y f g, ProgOf W c) ∧
    ∀ r : Round, W.1 (capAt (material p P T) π y f r) ≠ none → ∃ g ∈ bs, r.1.1 ∈ pathRows g

/-- A safe state: its hardwired register is safe. -/
abbrev Safe (bs : List (@Batch p.params)) (s : Store p M) : Prop :=
  SafeW π p P T y f bs s.2.1

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))
include hi

/-- **Stamping a batch keeps the register safe, the batch pushed.** -/
theorem safeW_stamp {bs : List (@Batch p.params)} (g : @Batch p.params)
    (c : DbReg X Z × Hw X Z) (h : SafeW π p P T y f bs c.2) :
    SafeW π p P T y f (g :: bs) (stampOf π p P T y f g c).2 := by
  let _ := p.params
  refine ⟨within_stamp3 _ _ c h.1, fun g' hg' c' hc' ↦ ?_, fun r hr ↦ ?_⟩
  · rcases List.mem_cons.mp hg' with rfl | hg'
    · exact progOf_stamp3 _ _ c hc' (batchProgs_frozen π (material p P T) y f hi g' c' hc')
    · exact progOf_within (within_stamp3_self _ _ c h.1) (h.2.1 g' hg' c' hc')
  · by_cases hm : capAt (material p P T) π y f r ∈ cellsH (batchProgs π (material p P T) y f g)
    · obtain ⟨s, hs, r', hr', e⟩ := mem_cellsH_batchProgs π (material p P T) y f hm
      rw [← hi e] at hr'
      exact ⟨g, List.mem_cons_self, hr' ▸ hs⟩
    · have e : (stampOf π p P T y f g c).2.1 (capAt (material p P T) π y f r) =
          c.2.1 (capAt (material p P T) π y f r) := ite_eq_right hm
      rw [e] at hr
      obtain ⟨g', hg', hs⟩ := h.2.2 r hr
      exact ⟨g', List.mem_cons_of_mem _ hg', hs⟩

/-- **The hardwired register after setup is safe**, with the batch `none` installed. -/
theorem safeW_initW : SafeW π p P T y f [none] (initW π p P T y f) := by
  let _ := p.params
  refine safeW_stamp π p P T y f hi (bs := []) none (emptyDb, hwEmpty X Z) ⟨?_, ?_, ?_⟩
  · exact ⟨fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h,
      fun _ _ h ↦ by simp [hwEmpty, Database.empty] at h⟩
  · exact fun g hg ↦ absurd hg List.not_mem_nil
  · exact fun r hr ↦ absurd rfl hr

end safe

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Pruning.Deploy

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Matrix IPFunctor Paths Core GraphLabels Spec Private StaticWave StaticWave.Triple
  StaticWave.GraphSigner QuantumBridge Security Security.Graph Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy GraphRuntime.Staged
open _root_.Quantum.Sponge hiding dw
open Stopped
open scoped ENNReal Kronecker Classical ComplexOrder
open GraphRuntime.Staged.Pruning.Deploy (stampOf SafeW Safe safeW_stamp roundProgs
  roundProgs_frozen batchProgs full)
open Qrom.Assembly.Trial (DSupp Supp dsupp_iff_supp)

/-! ## Supports of positive matrices -/

section psd

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A positive semidefinite matrix with a zero diagonal entry vanishes on its row and column. -/
theorem psd_apply_eq_zero {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) {a : α} (ha : σ a a = 0)
    (b : α) : σ b a = 0 ∧ σ a b = 0 := by
  have h0 : star (Pi.single a 1 : α → ℂ) ⬝ᵥ σ *ᵥ Pi.single a 1 = 0 := by
    simp [ha]
  have hv := congrFun (hσ.dotProduct_mulVec_zero_iff.mp h0) b
  have e1 : σ b a = 0 := by simpa using hv
  refine ⟨e1, ?_⟩
  have e := congrFun (congrFun hσ.1 a) b
  rw [← e, conjTranspose_apply, e1, star_zero]

theorem diag_eq_zero_of_diagMass {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) {S : Set α}
    (h : diagMass S σ = 0) {a : α} (ha : a ∈ S) : σ a a = 0 := by
  have h1 : S.indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a = 0 :=
    (Finset.sum_eq_zero_iff.mp h) a (Finset.mem_univ a)
  rw [Set.indicator_of_mem ha, ENNReal.ofReal_eq_zero] at h1
  have h2 := Complex.nonneg_iff.mp (hσ.diag_nonneg (i := a))
  exact Complex.ext (le_antisymm h1 h2.1) h2.2.symm

/-- **A positive matrix without mass off `G` is supported on `G`.** -/
theorem supp_of_diagMass {β : Type} {lab : α → β} {G : Set β} {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) (h : diagMass {a | lab a ∉ G} σ = 0) : QuerySupportedOn lab G σ := by
  intro i j hij
  refine ⟨by_contra fun hi ↦ hij ?_, by_contra fun hj ↦ hij ?_⟩
  · exact (psd_apply_eq_zero hσ (diag_eq_zero_of_diagMass hσ h hi) j).2
  · exact (psd_apply_eq_zero hσ (diag_eq_zero_of_diagMass hσ h hj) i).1

/-- A matrix supported on `G` has no mass on a set off `G`. -/
theorem diagMass_eq_zero_of_supp {β : Type} {lab : α → β} {G : Set β} {σ : Matrix α α ℂ}
    (hs : QuerySupportedOn lab G σ) {S : Set α} (hS : ∀ a ∈ S, lab a ∉ G) : diagMass S σ = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a ∈ S
  · have e : σ a a = 0 := by_contra fun h ↦ hS a ha (hs a a h).1
    rw [Set.indicator_of_mem ha, e, Complex.zero_re, ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem ha _

end psd

/-! ## Tails with every program in a class -/

section free

variable {S : Type} [DecidableEq S] {D : S → Type} {M : Type} [Fintype M] [DecidableEq M]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) (Q : HwProg X Z → Prop) {B C : QReg}
  {α : Type}

/-- The ledger charging every program not in `Q`. -/
noncomputable def progCharge : (recHwSpec X Z S M).Port → ℕ
  | .inl (.inr c) => if Q c then 0 else 1
  | _ => 0

theorem progCharge_prog {c : HwProg X Z} (h : Q c) :
    progCharge (S := S) (M := M) Q (.inl (.inr c)) = 0 :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'

/-- A reveal is free; only its actual values matter. -/
theorem revealThen_free (T : Finset S)
    {k : RevealVals D T × (Finset S × M) → QComp (tmplSpec X Z S D M good) B C α}
    (hk : ∀ m, IFreeM.IsChargeBound (realizeT v (k (restrictTo T v, m)))
      (portCharge (progCharge Q)) 0) :
    IFreeM.IsChargeBound (realizeT v (revealThen good T k)) (portCharge (progCharge Q)) 0 := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨le_rfl, fun b ↦ ?_⟩
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk _⟩

/-- A program in `Q` is free. -/
theorem progThen_free (q : LazyProg X Z S D) (hq : good q) (hQ : Q (q.realize v))
    {k : QComp (tmplSpec X Z S D M good) B C α}
    (hk : IFreeM.IsChargeBound (realizeT v k) (portCharge (progCharge Q)) 0) :
    IFreeM.IsChargeBound (realizeT v (progThen q hq k)) (portCharge (progCharge Q)) 0 := by
  refine (IFreeM.isChargeBound_liftBind_iff _ _ _).2
    ⟨(progCharge_prog (S := S) (M := M) Q hQ).le, fun _ ↦ ?_⟩
  change IFreeM.IsChargeBound _ _ (0 - progCharge (S := S) (M := M) Q (.inl (.inr (q.realize v))))
  rw [progCharge_prog (S := S) (M := M) Q hQ]
  exact (IFreeM.isChargeBound_liftBind_iff _ _ _).2 ⟨Nat.zero_le _, fun _ ↦ hk⟩

theorem bind_free {β γ : Type} {C' : QReg} {x : QComp (tmplSpec X Z S D M good) B C β}
    {k : β → QComp (tmplSpec X Z S D M good) C C' γ}
    (hx : IFreeM.IsChargeBound (realizeT v x) (portCharge (progCharge Q)) 0)
    (hk : ∀ b, IFreeM.IsChargeBound (realizeT v (k b)) (portCharge (progCharge Q)) 0) :
    IFreeM.IsChargeBound (realizeT v (x.bind k)) (portCharge (progCharge Q)) 0 := by
  rw [realizeT_bind₂]
  exact FreeM₂.isChargeBound_bind (n₂ := 0) hx hk

theorem runStage_free {β : Type} {port : Input → Stage X Z D M good B HashOutput}
    (hp : ∀ x, IFreeM.IsChargeBound (realizeT v (port x)) (portCharge (progCharge Q)) 0)
    {k : α → Stage X Z D M good B β}
    (hk : ∀ a, IFreeM.IsChargeBound (realizeT v (k a)) (portCharge (progCharge Q)) 0)
    (x : Calls α) :
    IFreeM.IsChargeBound (realizeT v (runStage port k x)) (portCharge (progCharge Q)) 0 := by
  induction x with
  | pure a => exact hk a
  | call q r ih =>
    rw [runStage]
    exact bind_free v Q (hp q) ih

variable [Params] (plan : Plan D) (par : PublicParameter)
  (port : GraphSigner.Input → Stage X Z D M good B HashOutput) {β : Type}
  (send : Option Signature → β) (release : Cell → Found → Install X Z D M good B)

/-- **The tail is free when its calls and its installations are.** -/
theorem pubCont_free
    (hp : ∀ x, IFreeM.IsChargeBound (realizeT v (port x)) (portCharge (progCharge Q)) 0)
    (hr : ∀ a g, IFreeM.IsChargeBound (realizeT v (release a g)) (portCharge (progCharge Q)) 0)
    (wc : ℕ) (tr : List (Base × HashOutput)) :
    IFreeM.IsChargeBound (realizeT v (Trial.pubCont plan par port send release wc tr))
      (portCharge (progCharge Q)) 0 := by
  unfold Trial.pubCont
  split
  · exact IFreeM.isChargeBound_pure _ _
  · refine Fetch.cost v _ (fun _ ↦ rfl) _ fun _ ↦ runStage_free v Q hp (fun ans ↦ ?_) _
    split
    · exact IFreeM.isChargeBound_pure _ _
    · exact bind_free v Q (hr _ _) fun _ ↦
        Fetch.cost v _ (fun _ ↦ rfl) _ fun _ ↦ IFreeM.isChargeBound_pure _ _

end free

/-! ## The installation programs -/

section paths

variable [Params] {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (mat : Mat)
  (y : Round → X) (f : JointKey) (T : Private.Table) {B : QReg} {α : Type}
  (Q : HwProg X Z → Prop) (hQ : ∀ r, ∀ c ∈ roundProgs π mat y f r, Q c)

include hQ

theorem openRound_free (r : Round) {k : X × Z → QComp (Joint.Circuit M) B B α}
    (hk : IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y r, capAt mat π y f r))) (portCharge (progCharge Q)) 0) :
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openRound π r (entr mat π (keys f).1 (keys f).2 y r.1.1 r.1.2.val) k))
      (portCharge (progCharge Q)) 0 := by
  unfold Joint.openRound Joint.peek
  dsimp only
  refine revealThen_free _ Q _ fun _ ↦ revealThen_free _ Q _ fun _ ↦ revealThen_free _ Q _ fun _ ↦ ?_
  exact progThen_free _ Q _ _ (hQ r _ List.mem_cons_self) (progThen_free _ Q _ _
    (hQ r _ (List.mem_cons_of_mem _ List.mem_cons_self)) (progThen_free _ Q _ _
      (hQ r _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hk))

theorem openThrough_free (s : Position) (j : ℕ) (hj : j < nBlk s)
    (k : X × Z → QComp (Joint.Circuit M) B B α)
    (hk : IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (k (y (atBlock s j hj), capAt mat π y f (atBlock s j hj)))) (portCharge (progCharge Q)) 0) :
    IFreeM.IsChargeBound (realizeT (GraphSigner.assign (V := Val) (assignment y f) T)
      (Joint.openThrough π s (bl mat y s) j hj k)) (portCharge (progCharge Q)) 0 := by
  induction j generalizing k with
  | zero => exact openRound_free π mat y f T Q hQ (atBlock s 0 hj) hk
  | succ j ih =>
    rw [Joint.openThrough]
    refine ih (by omega) _ ?_
    have he : y (atBlock s j (by omega)) = yAt y s j := by
      rw [yAt, dite_eq_left (show j < nBlk s by omega)]
      rfl
    dsimp only
    rw [he]
    exact openRound_free π mat y f T Q hQ (atBlock s (j + 1) hj) hk

end paths

section install

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (B : QReg) (Q : HwProg X Z → Prop)
  (hQ : letI := p.params; ∀ r, ∀ c ∈ roundProgs π (material p P T) y f r, Q c)

include hQ

theorem emit_free (s : @Position p.params) :
    IFreeM.IsChargeBound (realizeT (Pruning.world p T y f) (emit (M := M) π p P T B s))
      (portCharge (progCharge Q)) 0 := by
  let _ := p.params
  unfold emit
  refine revealThen_free _ Q _ fun _ ↦ ?_
  change IFreeM.IsChargeBound (realizeT _ (Joint.openThrough π s (blocks
    (((reader p P T).payload (material p P T).P s).get (assign (V := Val) (assignment y f) T)))
      (nBlk s - 1) _ fun _ ↦ QuantumComp₂.pure ())) _ _
  rw [payload_eq p P T y f s]
  exact openThrough_free π (material p P T) y f T Q hQ s _ _ _ (IFreeM.isChargeBound_pure _ _)

/-- **Every program of an installation, on every path, is in `Q`.** -/
theorem install_free (g : @Batch p.params) :
    IFreeM.IsChargeBound (realizeT (Pruning.world p T y f) (install (M := M) π p P T B g))
      (portCharge (progCharge Q)) 0 := by
  let _ := p.params
  exact batch_zero _ fun s _ ↦ emit_free π p P T y f B Q hQ s

end install

end leanSphincs.QuantumGame.Qrpm.DeployTrial

namespace leanSphincs.QuantumGame.Qrpm.DeployTrial

open Matrix IPFunctor Paths Core GraphLabels Spec Private StaticWave StaticWave.Triple
  StaticWave.GraphSigner QuantumBridge Security Security.Graph Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid Qrom.Assembly.Deploy GraphRuntime.Staged
open _root_.Quantum.Sponge hiding dw
open Stopped
open scoped ENNReal Kronecker Classical ComplexOrder
open GraphRuntime.Staged.Pruning.Deploy (stampOf SafeW Safe safeW_stamp roundProgs
  roundProgs_frozen batchProgs full)
open Qrom.Assembly.Trial (DSupp Supp dsupp_iff_supp dsupp_noBot_iff)

/-! ## The tail of the QRPM signer -/

section sign

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile) (P : Word)
  (T : Table) (y : @Round p.params → X) (f : JointKey) (us : Req → Mark M) (m₀ : M) (m : Req)
  {A : QReg} (t : (Z → X) × (X → Z) × (X → Z))

local notation "Co" => @Paths.Joint.Coord p.params
local notation "Rt" => runtimeR (X := X) (Z := Z) ((∅ : Finset Co), m₀)

/-- **The batch issued by the tail**: the accepted cell with the selection at the table, if any. -/
noncomputable def issued (tr : List (Base × HashOutput)) : @Batch p.params :=
  letI := p.params
  match accepted digestLands tr with
  | none => none
  | some a => (foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19)
      a).map fun g ↦ (a, g)

/-- The installed batches after the tail: the issued batch, if any, pushed. -/
noncomputable def push (bs : List (@Batch p.params)) (tr : List (Base × HashOutput)) :
    List (@Batch p.params) :=
  match issued π p P T y f t tr with
  | none => bs
  | some af => some af :: bs

/-- **The move of the tail is the stamp of the issued batch.** -/
theorem moveR_eq (tr : List (Base × HashOutput)) :
    moveR π p P T y f t tr = match issued π p P T y f t tr with
      | none => id
      | some af => stampOf π p P T y f (some af) := by
  let _ := p.params
  unfold moveR move issued
  generalize accepted digestLands tr = o
  cases o with
  | none => rfl
  | some a =>
    dsimp only
    generalize foundAt π t (Pruning.world p T y f) (schedule p P T) (material p P T).P (2^19) a = o
    cases o <;> rfl

variable (hi : Function.Injective (@capAt p.params (material p P T) π y f))

include hi in
/-- **The move of the tail keeps the register safe**, the issued batch pushed. -/
theorem safeW_moveR (tr : List (Base × HashOutput)) {bs : List (@Batch p.params)}
    (c : DbReg X Z × Hw X Z) (h : SafeW π p P T y f bs c.2) :
    SafeW π p P T y f (push π p P T y f t bs tr) (moveR π p P T y f t tr c).2 := by
  rw [moveR_eq]
  unfold push
  generalize issued π p P T y f t tr = o
  cases o with
  | none => exact h
  | some af => exact safeW_stamp π p P T y f hi (some af) c h

include hi in
/-- **After the tail, the state stays safe**, the issued batch pushed: on every branch, for states
of the invariant. -/
theorem contR_safe (tr : List (Base × HashOutput)) (ρ : SubState (A × (Rt).D))
    (hρ : Inv3 (reg π p P T y t) t ρ.matrix) {bs : List (@Batch p.params)}
    (hs : Supp {s | Safe π p P T y f bs s} ρ.matrix) (r : Resp) :
    Supp {s | Safe π p P T y f (push π p P T y f t bs tr) s}
      (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).post ρ r).matrix := by
  by_cases hr : r = responseR π p P T y f t tr
  · subst hr
    refine supp_of_diagMass (SubState.posSemidef _) ?_
    have e := contR_mass_eq π p P T y f us m₀ m t hi tr ρ.matrix ρ.posSemidef hρ
      {c | ¬ SafeW π p P T y f (push π p P T y f t bs tr) c.2}
    refine e.trans (diagMass_eq_zero_of_supp hs fun a ha hsafe ↦ ha ?_)
    exact safeW_moveR π p P T y f t hi tr _ hsafe
  · intro i j hij
    exact absurd (by
      change (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).branch r ρ.matrix) i j = 0
      rw [contR_branch_eq_zero π p P T y f us m₀ m t tr ρ.matrix hρ hr]
      rfl) hij

include hi in
/-- **After the tail, the state stays safe**, in the decompressed support. -/
theorem contR_dsupp_safe (tr : List (Base × HashOutput)) (ρ : SubState (A × (Rt).D))
    (hρ : Inv3 (reg π p P T y t) t ρ.matrix) {bs : List (@Batch p.params)}
    (hs : DSupp {s | Safe π p P T y f bs s} ρ.matrix) (r : Resp) :
    DSupp {s | Safe π p P T y f (push π p P T y f t bs tr) s}
      (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).post ρ r).matrix := by
  have hG : ∀ bs' : List (@Batch p.params), ∀ s s' : (Rt).D, s.2 = s'.2 →
      s ∈ {s | Safe π p P T y f bs' s} → s' ∈ {s | Safe π p P T y f bs' s} :=
    fun _ s s' h hs ↦ by
      change SafeW π p P T y f _ s'.2.1
      rw [← h]
      exact hs
  exact (dsupp_iff_supp (hG _) _).mpr (contR_safe π p P T y f us m₀ m t hi tr ρ hρ
    ((dsupp_iff_supp (hG bs) _).mp hs) r)

/-- A program of a register off `B` is off `B`. -/
theorem progOff_of {Bg : Registry X Z} {F : Hw X Z} (hF : OffW Bg F) {c : HwProg X Z}
    (hc : ProgOf F c) : ProgOff Bg c := by
  cases c with
  | programH z w =>
    intro hz
    change F.1 z = some w at hc
    rw [hF.1 z hz] at hc
    cases hc
  | programK x w =>
    intro hx
    change F.2.1 x = some w at hc
    rw [hF.2.1 x hx] at hc
    cases hc
  | programK' x w =>
    intro hx
    change F.2.2 x = some w at hc
    rw [hF.2.2 x hx] at hc
    cases hc

theorem progCharge_off {S : Type} [DecidableEq S] {Bg : Registry X Z} :
    ∀ i, progCharge (S := S) (M := M) (ProgOff Bg) i = 0 → OffTriple (Finset S × M) Bg i := by
  rintro (((i | c) | w) | T') h
  · trivial
  · trivial
  · by_contra hw
    have e : progCharge (S := S) (M := M) (ProgOff Bg) (.inl (.inr w)) = 1 :=
      ite_eq_right_iff.mpr fun h' ↦ absurd h' hw
    rw [e] at h
    exact one_ne_zero h
  · trivial

include hi in
/-- **Every program of the tail, on every path, is a row of the full frozen register**: so the
tail is free in the ledger charging every program on a registry off the frozen register. -/
theorem contR_free {Bg : Registry X Z} (hoff : OffW Bg (full π p P T y f))
    (tr : List (Base × HashOutput)) :
    IFreeM.IsChargeBound (realizeT (Pruning.world p T y f) (Trial.contR π p P T us m tr (A := A)))
      (portCharge (progCharge (S := Co) (M := M) (ProgOff Bg))) 0 := by
  let _ := p.params
  have hQ : ∀ r, ∀ c ∈ roundProgs π (material p P T) y f r, ProgOff Bg c :=
    fun r c hc ↦ progOff_of hoff (roundProgs_frozen π _ y f hi r c hc)
  unfold Trial.contR
  exact pubCont_free _ _ _ _ _ _ _
    (fun x ↦ (ask_charge _ _ (r := 0) (fun _ ↦ le_rfl) π _ A x).mono (Nat.mul_zero 3).le)
    (fun a g ↦ install_free π p P T y f A _ hQ _) _ tr

include hi in
/-- **The tail keeps every decompressed database event on a registry off the frozen register.** -/
theorem contR_dsupp_db {Bg : Registry X Z} (hoff : OffW Bg (full π p P T y f))
    {F : DbReg X Z → Prop} (hF : On Bg F) (tr : List (Base × HashOutput))
    (ρ : SubState (A × (Rt).D)) (hρ : DSupp {s : (Rt).D | F s.1} ρ.matrix) (r : Resp) :
    DSupp {s : (Rt).D | F s.1}
      (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).post ρ r).matrix :=
  Trial.dsupp_run3 _ {s : (Rt).D | F s.1} hF (fun _ ↦ Iff.rfl) _ progCharge_off _
    (contR_free π p P T y f us m hi hoff tr) r hρ

include hi in
/-- **The tail keeps the triple sector** of a registry off the frozen register. -/
theorem contR_sector {Bg : Registry X Z} (hoff : OffW Bg (full π p P T y f))
    (tr : List (Base × HashOutput)) (ρ : Matrix (A × (Rt).D) (A × (Rt).D) ℂ)
    (hρ : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj (secSet3 (Finset Co × M) Bg t)) ρ = ρ)
    (r : Resp) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj (secSet3 (Finset Co × M) Bg t))
        (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
          (Trial.contR π p P T us m tr))).branch r ρ) =
      ((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).branch r ρ := by
  have h := Sector.run₂_branch_conj_of_charge_zero LocalSig.Interp.instruments (Rt) _ _
    (runtimeR_step_comm_of_charge3 _ _ progCharge_off (secSet3 (Finset Co × M) Bg t)
      (on_secEvent3 Bg t) (fun _ ↦ Iff.rfl))
    (realizeT (Pruning.world p T y f) (Trial.contR π p P T us m tr (A := A)))
    (contR_free π p P T y f us m hi hoff tr) r ρ
  exact h.symm.trans (congrArg _ hρ)

include hi in
/-- **The tail keeps the invariant** on safe states, for the trial registry off the frozen
register. -/
theorem contR_inv3 (hoff : OffW (reg π p P T y t) (full π p P T y f))
    (tr : List (Base × HashOutput)) (ρ : SubState (A × (Rt).D))
    (hρ : Inv3 (reg π p P T y t) t ρ.matrix) {bs : List (@Batch p.params)}
    (hs : Supp {s | Safe π p P T y f bs s} ρ.matrix) (r : Resp) :
    Inv3 (reg π p P T y t) t (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
      (Trial.contR π p P T us m tr))).post ρ r).matrix := by
  refine ⟨contR_sector π p P T y f us m₀ m t hi hoff tr ρ.matrix hρ.1 r, fun i j hij ↦ ?_⟩
  have h := contR_safe π p P T y f us m₀ m t hi tr ρ hρ hs r i j hij
  exact ⟨offW_of_within h.1.1 hoff, offW_of_within h.2.1 hoff⟩

/-- **The tail creates no empty decompressed cell.** -/
theorem contR_noBot (tr : List (Base × HashOutput)) (ρ : SubState (A × (Rt).D))
    (hρ : DSupp {s : (Rt).D | NoBotDb s.1} ρ.matrix) (r : Resp) :
    DSupp {s : (Rt).D | NoBotDb s.1}
      (((Rt).run₂ .instruments (realizeT (Pruning.world p T y f)
        (Trial.contR π p P T us m tr))).post ρ r).matrix :=
  (dsupp_noBot_iff _).mpr (TotalDB.runtimeR_run₂_post_decNoBot _ _ r ((dsupp_noBot_iff _).mp hρ))

end sign

end leanSphincs.QuantumGame.Qrpm.DeployTrial
