module

public import Proof.Qrpm.Multi.Pruned
public import Proof.Qrpm.Multi.ProgramCost
public import Proof.Qrpm.Multi.SectorSplit
public import Proof.Qrpm.Multi.Registry
public import Proof.Qrpm.Assembly.FixedSplitQrpm

@[expose] public section

/-!
# The joint pruned game and registry partitions

The multi-user analogue of `Assembly/FixedSplitQrpm`. For a registry `Bg` of cells of `h`, `k`,
`k'` of the **common** database:

* **The paths avoid `Bg`** (`PathOffₙ`: every user's actual path, on its own material and round
  outputs and the shared keys, avoids `Bg`). Then the setups of all users
  (`setupPrefix_reg_free`), every framed request of every user at every private word
  (`issueAt_reg_free`) and the judge of the selected user (`judgeₙ_reg_free`, without hypothesis)
  have zero registry charge (`FixedSplit.regCharge`) on the joint machine. A lane's ports carry the
  same program cells (`regCharge_recPort`).
* **Clear projections.** The keyed clear set `clearAt` of key `(i, m)` tests incidence of user `i`'s
  labels at the frozen masks. On a clean window of user `i` (`CleanK`) it is invariant under changes
  of the cells of `Bg` (`clearAt_invariant`); dropping unclean windows (`clearOffₙ`) always gives an
  invariant family, equal to the clear family on clean windows. `H_msg` labels of every user never
  have a trial rate of any user as `k` cell (`cleanK_rates`, `cleanK_gRates`).
* **One stage of the joint pruned game** (`pruned_split_regₙ`): for any clear family invariant off
  `Bg`, from any substate without empty decompressed cell, the pruned game of all users is the sum
  over the tables on `Bg` of the game on the sector cuts of the common database.
-/

open IPFunctor
open scoped ENNReal Classical

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.Load _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.Qrpm.FixedSplit
open Spec Private QuantumBridge Stopped StaticWave StaticWave.Triple StaticWave.GraphSigner
  _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid
open Keyed (Memo Key)

/-! ## Lanes carry the same program cells -/

section charge

/-- **The registry charge of a lane port** is the registry charge of the user's port. -/
theorem regCharge_recPort {n : ℕ} {S G : Type} [DecidableEq S] [DecidableEq G] {D : S → Type}
    {E : G → Type} {M : Type} (ι : Lane n D E) (Bg : Registry X Z) :
    (fun j ↦ regCharge (S := G) (M := Fin n → M) Bg (ι.recPort j)) =
      regCharge (S := S) (M := M) Bg := by
  funext j
  rcases j with ((j | c) | c) | T
  · rfl
  · rfl
  · cases c <;> rfl
  · rfl

end charge

variable {M : Type} [Fintype M] [DecidableEq M] (π : Equiv.Perm (X × Z)) (p : Profile)
  {n P : ℕ} (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M) (m₀ : Fin n → M)
  (b : Multi.Adversary n P Parallel.Rpm) (Bg : Registry X Z)

/-! ## The paths off a registry -/

/-- **Every user's actual path avoids `Bg`**: no installed cap in `Bg.1`, no frozen `k` row in
`Bg.2.1`, no frozen `k'` row in `Bg.2.2`, on each user's material and round outputs with the shared
keys. -/
def PathOffₙ : Prop :=
  letI := p.params
  ∀ i, PathOff Bg (Core.material p (A i) (table w i)) π (ys w i) (fs w)

section pieces

variable {π p A w Bg} (hpath : PathOffₙ π p A w Bg)
include hpath

/-- **The users' setups have zero registry charge.** -/
theorem setupPrefix_reg_free :
    IFreeM.IsChargeBound (setupPrefix (M := M) π p A w)
      (portCharge (regCharge (S := @Coord p.params n) (M := Fin n → M) Bg)) 0 := by
  let _ := p.params
  refine Multi.Shared.seqUnit_cost fun i ↦ liftRₙ_cost i _ ?_
  rw [regCharge_recPort]
  exact setup_reg_free π p (A i) (table w i) (ys w i) (fs w) Bg (hpath i)

/-- **Every framed request of every user, at every private word, has zero registry charge.** -/
theorem issueAt_reg_free (z : Word) (i : Fin n) {E' : QReg} (m : Req) (E : QReg)
    (e : E' ≃ U × E) :
    IFreeM.IsChargeBound (realizeT w (framed (issueAt π p A w us z i) m E e))
      (portCharge (regCharge (S := @Coord p.params n) (M := Fin n → M) Bg)) 0 := by
  let _ := p.params
  have hf : framed (issueAt π p A w us z i) m E e =
      liftₙ i (framed (fun m B ↦ publishSign π p (A i) (table w i) (fun _ ↦ z) us m B) m E e) :=
    framed_liftₙ i _ m E e
  rw [hf]
  refine liftₙ_cost i _ w ?_
  rw [regCharge_recPort, restrict_eq]
  exact cost_framed _ _ _ E e (publish_reg_free π p (A i) (table w i) (ys w i) (fs w) us Bg
    (hpath i) z m E')

end pieces

/-- **The judge has zero registry charge**: it only reads. -/
theorem judgeₙ_reg_free (o : Multi.Output n) :
    IFreeM.IsChargeBound (judgeₙ (M := M) π p A w o)
      (portCharge (regCharge (S := @Coord p.params n) (M := Fin n → M) Bg)) 0 := by
  let _ := p.params
  rw [← verdict_judge π p A w o]
  exact (verdictₙ_cost π p A (regCharge Bg) (r := 0) (fun _ ↦ le_rfl) (dataₙ p A w) w o).mono
    (by omega)

/-! ## Clear projections -/

section clear

/-- **A clean keyed window**: every label of user `i`'s window at `(m, w')` has its frozen cells
off `Bg`. -/
def CleanK (κ : Key n) (w' : Word) : Prop :=
  letI := p.params
  Clean π p (A κ.1) (ys w κ.1) (fs w) Bg κ.2 w'

variable {π p A w Bg}

omit [Fintype M] [DecidableEq M] in
/-- **On a clean keyed window, the keyed clear set is invariant under changes of the cells of
`Bg`.** -/
theorem clearAt_invariant {B : QReg} {κ : Key n} {w' : Word} (h : CleanK π p A w Bg κ w') :
    Invariant Bg (clearAt (M := M) π p A w B κ w') := by
  let _ := p.params
  intro a a' hab
  have hw : a.2.2 = a'.2.2 := hab.2.2.2.2
  have key : ∀ d ∈ window (Prod.mk κ.2) (base w') (limit p),
      (d ∈ touched (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
          (keys (fs w)).2 π a.2.1 ∪
        touched (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
          (keys (fs w)).2 π a.2.2.1 ∪
          aliasLabels (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
            (keys (fs w)).2 π κ.2) ↔
      (d ∈ touched (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
          (keys (fs w)).2 π a'.2.1 ∪
        touched (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
          (keys (fs w)).2 π a'.2.2.1 ∪
          aliasLabels (A κ.1).toList (GraphLabels.rootBytes p (ys w κ.1)) (keys (fs w)).1
            (keys (fs w)).2 π κ.2) := fun d hd ↦ by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      touched_congr π p (A κ.1) (ys w κ.1) (fs w) Bg hab.2.1 hab.2.2.1 hab.2.2.2.1 (h d hd), hw]
  simp only [clearAt, clearKey, Set.mem_compl_iff, Set.mem_ofPred_eq]
  exact not_congr (exists_congr fun d ↦ and_congr_left fun hd ↦ key d hd)

variable (π p A w Bg) in
/-- **The keyed clear family restricted to clean windows.** -/
def clearOffₙ (B : QReg) (κ : Key n) (w' : Word) : Set (B × @Storeₙ p.params M n) :=
  {a | CleanK π p A w Bg κ w' ∧ a ∈ clearAt π p A w B κ w'}

omit [Fintype M] [DecidableEq M] in
/-- **The restricted keyed clear family is always invariant off `Bg`.** -/
theorem clearOffₙ_invariant (B : QReg) (κ : Key n) (w' : Word) :
    Invariant Bg (clearOffₙ (M := M) π p A w Bg B κ w') := by
  intro a a' hab
  by_cases h : CleanK π p A w Bg κ w'
  · exact and_congr Iff.rfl (clearAt_invariant h a a' hab)
  · exact ⟨fun ha ↦ absurd ha.1 h, fun ha ↦ absurd ha.1 h⟩

omit [Fintype M] [DecidableEq M] in
theorem clearOffₙ_subset (B : QReg) (κ : Key n) (w' : Word) :
    clearOffₙ (M := M) π p A w Bg B κ w' ⊆ clearAt π p A w B κ w' := fun _ ha ↦ ha.2

omit [Fintype M] [DecidableEq M] in
theorem clearOffₙ_of_clean {B : QReg} {κ : Key n} {w' : Word} (h : CleanK π p A w Bg κ w') :
    clearOffₙ (M := M) π p A w Bg B κ w' = clearAt π p A w B κ w' :=
  Set.ext fun _ ↦ ⟨fun ha ↦ ha.2, fun ha ↦ ⟨h, ha⟩⟩

omit [Fintype M] [DecidableEq M] in
/-- Restricting to clean windows keeps the invariance off any registry `B'` for which the clear
family is invariant. -/
theorem clearOffₙ_invariant_of {B' : Registry X Z} (B : QReg) (κ : Key n) (w' : Word)
    (h : CleanK π p A w Bg κ w' → Invariant B' (clearAt (M := M) π p A w B κ w')) :
    Invariant B' (clearOffₙ (M := M) π p A w Bg B κ w') := by
  intro a a' hab
  by_cases hc : CleanK π p A w Bg κ w'
  · exact and_congr Iff.rfl (h hc a a' hab)
  · exact ⟨fun ha ↦ absurd ha.1 hc, fun ha ↦ absurd ha.1 hc⟩

variable (π p A w) in
/-- **No `H_msg` label of any user has a trial rate of any user as `k` cell**: every keyed window
is clean for a registry with only trial rates in `k` and nothing in `h`, `k'`. -/
theorem cleanK_rates {R : Finset X}
    (hR : letI := p.params; ∀ x ∈ R, ∃ P' data key c, x = FixedTrial.trialRate P' data key c)
    (κ : Key n) (w' : Word) : CleanK π p A w (∅, R, ∅) κ w' := by
  let _ := p.params
  intro d _
  refine ⟨Finset.notMem_empty _, fun hx ↦ ?_, Finset.notMem_empty _⟩
  obtain ⟨P', data, key, c, he⟩ := hR _ hx
  exact FixedTrial.hmIn_fst_ne_trialRate P' data key c Vector.length_toList
    (rootBytes_length p (ys w κ.1)) d he

variable (π p A w) in
/-- Every keyed window is clean for the global trial rates of any materials. -/
theorem cleanK_gRates (Ms : Fin n → @Mat p.params) (y : Fin n → @Round p.params → X)
    (κ : Key n) (w' : Word) :
    CleanK π p A w (∅, @gRates p.params n Ms y, ∅) κ w' := by
  let _ := p.params
  refine cleanK_rates π p A w (fun x hx ↦ ?_) κ w'
  obtain ⟨iq, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨_, _, _, _, rfl⟩

end clear

/-! ## One stage of the joint pruned game -/

section stage

/-- The joint pruned game for any keyed clear family and starting substate. -/
noncomputable def prunedWithₙ (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (ρ : SubState (U × @Storeₙ p.params M n)) : ℝ≥0∞ :=
  letI := p.params
  letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
  Keyed.pruned id (oracleₙ p m₀) w (issueAt π p A w us) (judgeₙ π p A w) Multi.Shared.Won
    G (userAt π p A w b) (fun _ ↦ none) ρ

theorem prunedAtₙ_eq :
    prunedAtₙ π p A w us m₀ b =
      prunedWithₙ π p A w us m₀ b (clearAt π p A w) (entryAt π p A w m₀) :=
  rfl

/-- **One stage of the split of the joint pruned game.** For a registry avoided by every user's
actual path, any keyed clear family invariant off it, and any starting substate without empty
decompressed cell, the pruned game of all users is the sum over the tables on the registry of the
game on the sector cuts of the common database. -/
theorem pruned_split_regₙ (hpath : PathOffₙ π p A w Bg)
    (G : ∀ B : QReg, Key n → Word → Set (B × @Storeₙ p.params M n))
    (hG : ∀ (B : QReg) κ w', Invariant Bg (G B κ w')) (ρ : SubState (U × @Storeₙ p.params M n))
    (hρ : TotalDB.DecNoBot ρ.matrix) :
    prunedWithₙ π p A w us m₀ b G ρ =
      ∑' t : RegTab Bg, prunedWithₙ π p A w us m₀ b G
        (Sector.ecut (secSet3 (JMem n (@Coord p.params n) M) Bg (extend3 Bg t)) ρ) := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact prunedK_split3 (∅, m₀) Bg (regCharge Bg) (regCharge_off Bg) id w (issueAt π p A w us)
    (judgeₙ π p A w) G Multi.Shared.Won MeasurableSpace.measurableSet_top
    (fun u m E e z ↦ issueAt_reg_free us hpath z u m E e) (fun o ↦ judgeₙ_reg_free π p A w Bg o)
    hG (userAt π p A w b) (fun _ ↦ none) ρ hρ

end stage

end leanSphincs.QuantumGame.Multi.Qrpm

end
