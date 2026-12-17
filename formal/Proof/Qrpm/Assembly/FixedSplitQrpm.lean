module

public import Proof.Qrpm.Assembly.FixedSplitCore
public import Proof.Qrpm.Assembly.PrunedBound
public import Proof.Qrpm.Assembly.FixedTrialFrozen
public import Proof.Quantum.Stopped.TranslateCost

@[expose] public section

/-!
# Deterministic compatibility of the QRPM pruned game with registry partitions

For a registry `B` of cells of `h`, `k`, `k'`:

* **The charge** `regCharge B`: one per program of a cell of `B`, zero elsewhere; its zero-charge
  ports are off `B` (`regCharge_off`).
* **The path avoids `B`** (`PathOff`: no installed cap in `B.1`, no frozen `k` row in `B.2.1`, no
  frozen `k'` row in `B.2.2`): then the setup, every framed signing request and every verification
  have zero charge (`setup_reg_free`, `issue_reg_free`, `judge_reg_free`).
* **Clear projections.** The clear set `Pruning.clear` tests label incidence at the *frozen* masks:
  a window whose labels have frozen cells off `B` (`Clean B m w`) gives a clear set invariant under
  changes of the cells of `B` (`clear_invariant`). The `H_msg` labels never have a trial rate as
  `k` cell (`clean_rates`). Dropping the windows that are not clean (`clearOff`) always gives an
  invariant family (`clearOff_invariant`), equal to the clear set on clean windows
  (`clearOff_of_clean`).
* **One stage of the QRPM pruned game** (`pruned_split_reg`): for any clear family invariant off
  `B`, from any substate without empty decompressed cell (the entry: `decNoBot_entry`), the pruned
  game is the sum over the tables on `B` of the pruned game on the sector cuts.
-/

open Matrix IPFunctor
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Qrpm.FixedSplit

open StaticWave StaticWave.Triple StaticWave.GraphSigner _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped
  Private Paths Core GraphLabels Load Spec GraphRuntime.Staged GraphRuntime.Staged.Pruning
  QuantumBridge Security

/-! ## The charge of a registry -/

section charge

variable {S M : Type}

/-- **The charge of a registry**: one per program of one of its cells. -/
def regCharge (B : Registry X Z) : (recHwSpec X Z S M).Port → ℕ
  | .inl (.inr (.programH z _)) => if z ∈ B.1 then 1 else 0
  | .inl (.inr (.programK x _)) => if x ∈ B.2.1 then 1 else 0
  | .inl (.inr (.programK' x _)) => if x ∈ B.2.2 then 1 else 0
  | _ => 0

/-- The zero-charge ports are off the registry. -/
theorem regCharge_off (B : Registry X Z) (i : (recHwSpec X Z S M).Port)
    (hi : regCharge (S := S) (M := M) B i = 0) : OffTriple (Finset S × M) B i := by
  rcases i with ((i | c) | q) | T
  · trivial
  · trivial
  · cases q with
    | programH z w =>
      change z ∉ B.1
      intro hz
      simp [regCharge, hz] at hi
    | programK x w =>
      change x ∉ B.2.1
      intro hx
      simp [regCharge, hx] at hi
    | programK' x w =>
      change x ∉ B.2.2
      intro hx
      simp [regCharge, hx] at hi
  · trivial

end charge

/-! ## The path off a registry -/

section path

variable [Params] {M : Type} [Fintype M] [DecidableEq M]

/-- **The actual path avoids `B`**: no installed cap in `B.1`, no frozen `k` row in `B.2.1`, no
frozen `k'` row in `B.2.2`. -/
def PathOff (B : Registry X Z) (mat : Mat) (π : Equiv.Perm (X × Z)) (y : Round → X)
    (f : JointKey) : Prop :=
  ∀ r : Round, capAt mat π y f r ∉ B.1 ∧ xp mat y r ∉ B.2.1 ∧ (midAt mat π y f r).1 ∉ B.2.2

variable (M) in
/-- On a path off `B`, the registry charge is free on the path. -/
theorem zeroOnPath_regCharge {B : Registry X Z} {mat : Mat} {π : Equiv.Perm (X × Z)}
    {y : Round → X} {f : JointKey} (h : PathOff B mat π y f) :
    ZeroOnPath M (regCharge B) π mat y f :=
  ⟨fun _ ↦ rfl, fun r _ ↦ by simp [regCharge, (h r).1], fun r _ ↦ by simp [regCharge, (h r).2.1],
    fun r _ ↦ by simp [regCharge, (h r).2.2]⟩

end path

/-! ## Zero charge of the pruned game's pieces -/

section pieces

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (B : Registry X Z)
  (hpath : letI := p.params; PathOff B (material p P T) π y f)

include hpath

/-- **The setup has zero charge.** -/
theorem setup_reg_free :
    letI := p.params
    IFreeM.IsChargeBound (setup π p P T y f M)
      (portCharge (regCharge (S := @Joint.Coord p.params) (M := M) B)) 0 := by
  let _ := p.params
  unfold setup
  refine FreeM₂.isChargeBound_bind (n₁ := 0) (n₂ := 0) ?_ fun _ ↦
    FreeM₂.isChargeBound_bind (n₂ := 0) (install_path_cost π p P T U y f
      (zeroOnPath_regCharge M hpath) none) fun _ ↦ ?_
  all_goals exact fetchAt_charge _ _ (fun _ ↦ rfl) _ (IFreeM.isChargeBound_pure _ _)

/-- **Every signing request has zero charge.** -/
theorem publish_reg_free (u : Word) (m : Req) (A : QReg) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (world p T y f) (publishSign π p P T (fun _ ↦ u) us m A))
      (portCharge (regCharge (S := @Joint.Coord p.params) (M := M) B)) 0 := by
  let _ := p.params
  have hz := zeroOnPath_regCharge M hpath
  have h : leanSphincs.Quantum.Truncation.scanCutoff p = limit p := by cases p <;> rfl
  have hr : ∀ c, regCharge (S := @Joint.Coord p.params) (M := M) B (.inl (.inl (.inr c))) ≤ 0 :=
    fun _ ↦ le_rfl
  refine (publishing_cost (regCharge B) _ _ _ _ _ _ _ hz.record
    (fun x ↦ ask_charge _ (regCharge B) hr π (us m) A x)
    (fun _ _ ↦ install_path_cost π p P T A y f hz _)).mono ?_
  simp

/-- **Every framed signing request has zero charge.** -/
theorem issue_reg_free {A : QReg} (m : Req) (E : QReg) (e : A ≃ U × E) (u : Word) :
    letI := p.params
    IFreeM.IsChargeBound (realizeT (world p T y f) (framed (issue π p P T us u) m E e))
      (portCharge (regCharge (S := @Joint.Coord p.params) (M := M) B)) 0 := by
  let _ := p.params
  exact cost_framed (issue π p P T us u) (world p T y f) _ E e
    (publish_reg_free π p P T y f us B hpath u m A)

omit hpath in
/-- **Every verification has zero charge**: it only reads. -/
theorem judge_reg_free (o : Output) :
    letI := p.params
    IFreeM.IsChargeBound (judge π p P T y f uv o)
      (portCharge (regCharge (S := @Joint.Coord p.params) (M := M) B)) 0 := by
  let _ := p.params
  unfold judge
  dsimp only
  rw [QuantumComp₂.map_eq_bind_pure, realizeT_bind₂]
  refine (FreeM₂.isChargeBound_bind (tag_verify_charge (world p T y f) _ (r := 0)
    (fun _ ↦ le_rfl) π uv P T _ o.1) fun _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by omega)

end pieces

/-! ## Clear projections -/

section clear

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (y : @Round p.params → X) (f : JointKey) (B : Registry X Z)

/-- A label whose frozen cells are off `B`. -/
def LabOff (d : Lab) : Prop :=
  capCell (keys f).1 (keys f).2 π (hmIn P.toList (rootBytes p y) d) ∉ B.1 ∧
    (hmIn P.toList (rootBytes p y) d).1 ∉ B.2.1 ∧
    rateOut (keys f).1 π (hmIn P.toList (rootBytes p y) d) ∉ B.2.2

/-- **A clean window**: every label of the window of `(m, w)` has its frozen cells off `B`. -/
def Clean (m : Req) (w : Word) : Prop :=
  letI := p.params
  ∀ d ∈ window (Prod.mk m) (base w) (limit p), LabOff π p P y f B d

/-- Off the cells of `B`, the touched labels of two databases agreeing off `B` agree. -/
theorem touched_congr {D D' : DbReg X Z} (h₁ : ∀ z ∉ B.1, D.1 z = D'.1 z)
    (h₂ : ∀ x ∉ B.2.1, D.2.1 x = D'.2.1 x) (h₃ : ∀ x ∉ B.2.2, D.2.2 x = D'.2.2 x) {d : Lab}
    (hd : LabOff π p P y f B d) :
    d ∈ touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π D ↔
      d ∈ touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π D' := by
  rw [mem_touched, mem_touched]
  unfold incident
  rw [mem_supp_iff, mem_supp_iff, mem_supp_iff, mem_supp_iff, mem_supp_iff, mem_supp_iff,
    h₁ _ hd.1, h₂ _ hd.2.1, h₃ _ hd.2.2]

/-- **On a clean window, the clear set is invariant under changes of the cells of `B`.** -/
theorem clear_invariant {A : QReg} {m : Req} {w : Word} (h : Clean π p P y f B m w) :
    Invariant B (clear π p P y f M A m w) := by
  intro a b hab
  have hw : a.2.2 = b.2.2 := hab.2.2.2.2
  have key : ∀ d ∈ window (Prod.mk m) (base w) (limit p),
      (d ∈ touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π a.2.1 ∪
        touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π a.2.2.1 ∪
          aliasLabels P.toList (rootBytes p y) (keys f).1 (keys f).2 π m) ↔
      (d ∈ touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π b.2.1 ∪
        touched P.toList (rootBytes p y) (keys f).1 (keys f).2 π b.2.2.1 ∪
          aliasLabels P.toList (rootBytes p y) (keys f).1 (keys f).2 π m) := fun d hd ↦ by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      touched_congr π p P y f B hab.2.1 hab.2.2.1 hab.2.2.2.1 (h d hd), hw]
  simp only [clear, Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact not_congr (exists_congr fun d ↦ and_congr_left fun hd ↦ key d hd)

variable (M) in
/-- **The clear family restricted to clean windows.** -/
def clearOff (A : QReg) (m : Req) (w : Word) : Set (A × Store p M) :=
  {a | Clean π p P y f B m w ∧ a ∈ clear π p P y f M A m w}

/-- **The restricted clear family is always invariant off `B`.** -/
theorem clearOff_invariant (A : QReg) (m : Req) (w : Word) :
    Invariant B (clearOff M π p P y f B A m w) := by
  intro a b hab
  by_cases h : Clean π p P y f B m w
  · exact and_congr Iff.rfl (clear_invariant π p P y f B h a b hab)
  · exact ⟨fun ha ↦ absurd ha.1 h, fun hb ↦ absurd hb.1 h⟩

theorem clearOff_subset (A : QReg) (m : Req) (w : Word) :
    clearOff M π p P y f B A m w ⊆ clear π p P y f M A m w := fun _ ha ↦ ha.2

theorem clearOff_of_clean {A : QReg} {m : Req} {w : Word} (h : Clean π p P y f B m w) :
    clearOff M π p P y f B A m w = clear π p P y f M A m w :=
  Set.ext fun _ ↦ ⟨fun ha ↦ ha.2, fun ha ↦ ⟨h, ha⟩⟩

/-- Restricting to clean windows keeps the invariance off any registry `B'` for which the clear
family is invariant. -/
theorem clearOff_invariant_of {B' : Registry X Z} (A : QReg) (m : Req) (w : Word)
    (h : Clean π p P y f B m w → Invariant B' (clear π p P y f M A m w)) :
    Invariant B' (clearOff M π p P y f B A m w) := by
  intro a b hab
  by_cases hc : Clean π p P y f B m w
  · exact and_congr Iff.rfl (h hc a b hab)
  · exact ⟨fun ha ↦ absurd ha.1 hc, fun hb ↦ absurd hb.1 hc⟩

theorem rootBytes_length : (rootBytes p y).length = N :=
  letI := p.params
  (bytesLE_length hashBytes _).trans hashBytes_eq

/-- **The `H_msg` labels never have a trial rate as `k` cell**: every window is clean for a
registry with only trial rates in `k` and nothing in `h`, `k'`. -/
theorem clean_rates (A : @PublicParameter p.params) (data : @GraphView.PublicData p.params)
    {R : Finset X}
    (hR : letI := p.params; ∀ x ∈ R, ∃ key c, x = FixedTrial.trialRate A data key c)
    (m : Req) (w : Word) : Clean π p P y f (∅, R, ∅) m w := by
  let _ := p.params
  intro d _
  refine ⟨Finset.notMem_empty _, fun hx ↦ ?_, Finset.notMem_empty _⟩
  obtain ⟨key, c, he⟩ := hR _ hx
  exact FixedTrial.hmIn_fst_ne_trialRate A data key c Vector.length_toList
    (rootBytes_length p y) d he

end clear

/-! ## One stage of the QRPM pruned game -/

section stage

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z))
  (p : Profile) (P : Word) (T : Table) (y : @Round p.params → X) (f : JointKey)
  (us : Req → Mark M) (uv : F → GraphKey.Mark M) (m₀ : M) (b : Adversary Ports)

/-- The pruned game of the QRPM cut, for any clear family and starting substate. -/
noncomputable def prunedWith (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (ρ : SubState (U × Store p M)) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Output × Bool) := ⊤
  Cut.pruned id (oracle p m₀) (world p T y f) (issue π p P T us) (judge π p P T y f uv) Won
    G (user π p P T y b) (fun _ ↦ none) ρ

theorem prunedAt_eq :
    prunedAt π p P T y f us uv m₀ b =
      prunedWith π p P T y f us uv m₀ b (clear π p P y f M) (entry π p P T y f m₀) := rfl

/-- **The entry has no empty decompressed cell.** -/
theorem decNoBot_entry :
    TotalDB.DecNoBot (entry π p P T y f m₀ (M := M)).matrix := by
  let _ := p.params
  exact decNoBot_after_init (∅, m₀) (setup π p P T y f M) (SubState.basis ())

/-- **One stage of the split of the QRPM pruned game.** For a registry `B` avoided by the actual
path, any clear family invariant off `B`, and any starting substate without empty decompressed
cell, the pruned game is the sum over the tables on `B` of the pruned game on the sector cuts. -/
theorem pruned_split_reg (B : Registry X Z)
    (hpath : letI := p.params; PathOff B (material p P T) π y f)
    (G : ∀ A : QReg, Req → Word → Set (A × Store p M))
    (hG : ∀ (A : QReg) m w, Invariant B (G A m w)) (ρ : SubState (U × Store p M))
    (hρ : TotalDB.DecNoBot ρ.matrix) :
    prunedWith π p P T y f us uv m₀ b G ρ =
      ∑' t : RegTab B, prunedWith π p P T y f us uv m₀ b G
        (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) B (extend3 B t)) ρ) := by
  let _ := p.params
  let _ : MeasurableSpace (Output × Bool) := ⊤
  exact pruned_split3 (∅, m₀) B (regCharge B) (regCharge_off B) id (world p T y f)
    (issue π p P T us) (judge π p P T y f uv) G Won MeasurableSpace.measurableSet_top
    (fun m E e u ↦ issue_reg_free π p P T y f us B hpath m E e u)
    (fun o ↦ judge_reg_free π p P T y f uv B o) hG (user π p P T y b) (fun _ ↦ none) ρ hρ

/-- **The starting weight of a registry sector of the entry.** -/
theorem wt_entry_le (B : Registry X Z)
    (hpath : letI := p.params; PathOff B (material p P T) π y f)
    (t : (Z → X) × (X → Z) × (X → Z)) :
    Cut.wt (Sector.ecut (secSet3 (Finset (@Joint.Coord p.params) × M) B t)
      (entry π p P T y f m₀)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ ^ B.1.card *
        ((Fintype.card Z : ℝ≥0∞)⁻¹ ^ B.2.1.card * (Fintype.card Z : ℝ≥0∞)⁻¹ ^ B.2.2.card) := by
  let _ := p.params
  exact wt_ecut_after_le (∅, m₀) B (regCharge B) (regCharge_off B) t (setup π p P T y f M)
    (setup_reg_free π p P T y f B hpath)

end stage

end leanSphincs.QuantumGame.Qrpm.FixedSplit

end
