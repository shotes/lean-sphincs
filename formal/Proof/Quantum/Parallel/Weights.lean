module

public import Proof.Quantum.Parallel.Expand
public import Proof.Quantum.Parallel.Graded
public import Proof.Quantum.Hybrid.GradedMasked

@[expose] public section

/-!
# The weights of one batch layer

The expansion `batchCmd` of one batch call makes the `P` scalar `h` calls of the serialized layer.
Its total hidden mass, against runtime 2 with record ports, is the sum of the lane masses of the
**input of the batch call** (`totalWeight_batchCmd_portMass`):

`totalWeight (portMass Q Hh Hk Hk') (batchCmd E ℓ) σ = ∑ j, laneHidden Hh j (callInput ℓ σ)` when
the `h` port satisfies `Q` (the sponge mass), and `0` otherwise (the read mass).

Lanes may repeat addresses: each lane is counted once, linearly. The lane mass of lane `j` is read
on the state before the batch, because the lanes applied before it commute with its projector
(`laneHidden_conj_hwPort`).

* `queryWeight_liftAux`, `totalWeight_frameBlock`: framing a program by a spectator keeps the
  weights of its calls, read on the state with the spectator traced out.
* `totalWeight_hLift`: calls lifted to the `h` port keep their weights.
* `totalWeight_serialPrefix`: the weights of the first `k` wire calls of a layer, each on the state
  after the earlier wires.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace Quantum.Parallel

open Quantum QuantumRuntime QuantumComp Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly
open leanSphincs.QuantumGame (frameBlock ofInterp)
open leanSphincs.QuantumGame.Parallel (serialPrefix wiresOf tupleEquiv hardware
  hardware_serialPrefix split others wireCall serialPrefix_succ)

/-! ## Weights of framed programs -/

section frame

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-- The partial trace of a relabelled framed step. -/
theorem traceRight_relabelOut {N : Type*} [Fintype N] [DecidableEq N] {ι : Type*}
    {B C : ι → Type*} [∀ i, Fintype (B i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (B i)]
    [∀ i, DecidableEq (C i)] {A' : Type*} [Fintype A']
    [DecidableEq A'] (F : Type*) [Fintype F] [DecidableEq F]
    (p : DSubInstrument N ι C) (f : ∀ i, C i ≃ B i × F) (g : N ≃ A' × F)
    (q : DSubInstrument A' ι B)
    (h : p.relabelOut f = DSubInstrument.bind (SubInstrument.relabel g) fun _ ↦ q.frame F)
    (i : ι) (σ : Matrix N N ℂ) :
    MatrixMap.traceRight (B i) F ((SubInstrument.relabel (f i)).branch () (p.branch i σ)) =
      q.branch i (MatrixMap.traceRight A' F ((SubInstrument.relabel g).branch () σ)) := by
  have hb := congrArg (fun r ↦ r.branch i σ) h
  simp only [DSubInstrument.relabelOut_branch_apply, DSubInstrument.branch_bind_unit,
    LinearMap.comp_apply, DSubInstrument.branch_frame_apply] at hb
  rw [SubInstrument.relabel_branch_apply, hb, ← LinearMap.comp_apply (MatrixMap.traceRight _ F),
    MatrixMap.traceRight_comp_amplify, LinearMap.comp_apply]

/-- The input of a call of a lifted program is the input of the call of the program, from the
state with the spectator traced out. -/
theorem callInput_liftAux {A M E F J : Type*} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Fintype J]
    [DecidableEq J] {D : Type*} [Fintype D] [DecidableEq D] (ℓ : A ≃ J × E) (e : M ≃ A × F)
    (σ : Matrix (M × D) (M × D) ℂ) :
    callInput (e.trans ((ℓ.prodCongr (Equiv.refl F)).trans (Equiv.prodAssoc J E F))) D σ =
      callInput ℓ D (MatrixMap.traceRight (A × D) F
        ((SubInstrument.relabel (liftEquiv e D)).branch () σ)) := by
  ext ⟨j, d⟩ ⟨j', d'⟩
  simp only [callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
    SubInstrument.relabel_branch_apply, submatrix_apply, Fintype.sum_prod_type]
  rfl

/-- **Framing keeps the weights.** The weights of the calls of `liftAux F x M e` are those of
`x`, from the state relabelled along `e` with the spectator `F` traced out. -/
theorem queryWeight_liftAux {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w} (F : QReg)
    (wt : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞) {A : QReg}
    (x : QuantumComp L spec X A) {M : QReg} (e : M ≃ A × F) (σ : Matrix (M × R.D) (M × R.D) ℂ)
    (j : ℕ) :
    R.queryWeight I.framed wt (liftAux F x M e) σ j =
      R.queryWeight I wt x
        (MatrixMap.traceRight (A × R.D) F ((SubInstrument.relabel (liftEquiv e R.D)).branch () σ))
        j := by
  induction x using QuantumComp.inductionOn generalizing M j with
  | pure _ y => rfl
  | primBind A o k ih =>
    rw [liftAux_primBind, queryWeight_primBind, queryWeight_primBind]
    refine tsum_congr fun b ↦ (ih b _ _ _).trans (congrArg (fun τ ↦ R.queryWeight I wt (k b) τ j)
      (traceRight_relabelOut (ι := L.Outcome o) (B := fun b ↦ L.next o b × R.D)
        (C := fun b ↦ (L.next o b × F) × R.D) F _ _ _ _ (R.frame_frame_comm F e (I o)) b σ))
  | queryBind A i E ℓ k ih =>
    rw [liftAux_queryBind]
    cases j with
    | zero =>
      rw [queryWeight_queryBind_zero, queryWeight_queryBind_zero, callInput_liftAux]
    | succ j =>
      rw [queryWeight_queryBind_succ, queryWeight_queryBind_succ]
      refine tsum_congr fun r ↦ (ih r _ _ _).trans
        (congrArg (fun τ ↦ R.queryWeight I wt (k r) τ j)
          (traceRight_relabelOut (ι := spec.Result i) (B := fun _ ↦ (spec.Out i × E) × R.D)
            (C := fun _ ↦ (spec.Out i × (E × F)) × R.D) F _ _ _ _
            (R.queryStep_liftAux F i E ℓ e) r σ))

/-- Interpreting local operations as instruments keeps the weights. -/
theorem queryWeight_ofInterp {L : LocalSig.{u, v}} (I : L.Interp) {X : QReg → Type w}
    (wt : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞) {A : QReg}
    (x : QuantumComp L spec X A) (σ : Matrix (A × R.D) (A × R.D) ℂ) (j : ℕ) :
    R.queryWeight LocalSig.Interp.instruments wt (ofInterp I x) σ j = R.queryWeight I wt x σ j := by
  induction x using QuantumComp.inductionOn generalizing j with
  | pure _ y => rfl
  | primBind A o k ih => exact tsum_congr fun b ↦ ih b _ _
  | queryBind A i E ℓ k ih =>
    cases j with
    | zero => rfl
    | succ j => exact tsum_congr fun r ↦ ih r _ _

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)

/-- A local instrument has no weight. -/
theorem totalWeight_act {A B : QReg} {α : Type}
    (wt : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞) (p : SubInstrument A B α)
    (σ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments wt (QComp.act (spec := spec) p) σ = 0 := by
  exact tsum_eq_zero_iff.mpr fun j ↦ tsum_eq_zero_iff.mpr fun b ↦ rfl

/-- **The weights of a framed block** are those of the block, from the state with the remainder
traced out. -/
theorem totalWeight_frameBlock {C A : QReg} (blk : QComp spec C C Unit) (E : QReg)
    (ℓ : A ≃ C × E) (Cs : ∀ i, Set (spec.In i × R.D)) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments (fun i ↦ diagMass (Cs i)) (frameBlock blk E ℓ) ρ =
      R.totalWeight .instruments (fun i ↦ diagMass (Cs i)) blk
        (MatrixMap.traceRight (C × R.D) E ((SubInstrument.relabel (liftEquiv ℓ R.D)).branch () ρ)) := by
  erw [totalWeight_diagMass_eq_conj R _ Cs _ hρ]
  rw [frameBlock]
  erw [R.totalWeight_bind .instruments (fun i ↦ MatrixMap.isCP_conj (setProj (Cs i))) _ _ hρ]
  simp only [totalWeight_act, tsum_zero, add_zero]
  erw [← totalWeight_diagMass_eq_conj R _ Cs _ hρ]
  exact tsum_congr fun j ↦ (queryWeight_ofInterp R _ _ _ ρ j).trans
    (queryWeight_liftAux R _ E _ blk ℓ ρ j)

end frame

/-! ## Weights of the `h` port -/

section hport

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M'] {P : ℕ}

theorem hLift_bind {L : LocalSig.{u, v}} {Ω Ψ : QReg → Type w} {A : QReg}
    (y : QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ω A)
    (g : ∀ u, Ω u → QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ψ u) :
    hLift X Z S M' (y.bind g) = (hLift X Z S M' y).bind fun u z ↦ hLift X Z S M' (g u z) := by
  induction y using QuantumComp.inductionOn with
  | pure _ _ => rfl
  | primBind _ o k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)
  | queryBind _ i E ℓ k ih => exact congrArg (IFreeM.liftBind _) (funext fun b ↦ ih b.down)

/-- Calls lifted to the `h` port keep their weights. -/
theorem queryWeight_hLift (Rt : QuantumRuntime (recHwSpec X Z S M')) {L : LocalSig.{u, v}}
    (I : L.Interp) (wt : ∀ i, Matrix ((recHwSpec X Z S M').In i × Rt.D)
      ((recHwSpec X Z S M').In i × Rt.D) ℂ → ℝ≥0∞) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ω A)
    (σ : Matrix (A × Rt.D) (A × Rt.D) ℂ) (j : ℕ) :
    Rt.queryWeight I wt (hLift X Z S M' y) σ j =
      (hOf X Z S M' Rt).queryWeight I (fun _ ↦ wt (hQ X Z S M')) y σ j := by
  induction y using QuantumComp.inductionOn generalizing j with
  | pure _ x => rfl
  | primBind _ o k ih => exact tsum_congr fun b ↦ ih b _ _
  | queryBind _ i E ℓ k ih =>
    cases j with
    | zero => rfl
    | succ j => exact tsum_congr fun r ↦ ih r _ _

theorem totalWeight_hLift (Rt : QuantumRuntime (recHwSpec X Z S M')) {L : LocalSig.{u, v}}
    (I : L.Interp) (wt : ∀ i, Matrix ((recHwSpec X Z S M').In i × Rt.D)
      ((recHwSpec X Z S M').In i × Rt.D) ℂ → ℝ≥0∞) {Ω : QReg → Type w} {A : QReg}
    (y : QuantumComp L (leanSphincs.QuantumGame.directSpec (wiresOf Z X)) Ω A)
    (σ : Matrix (A × Rt.D) (A × Rt.D) ℂ) :
    Rt.totalWeight I wt (hLift X Z S M' y) σ =
      (hOf X Z S M' Rt).totalWeight I (fun _ ↦ wt (hQ X Z S M')) y σ :=
  tsum_congr fun j ↦ queryWeight_hLift Rt I wt y σ j

end hport

/-! ## Weights of a serialized layer -/

section layer

variable {X Z T : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] [Fintype T] [DecidableEq T] {P : ℕ}

/-- **The weights of the first `k` wires of a layer**: the weight of wire `j` read on its input,
the state after the wires below `j`. -/
theorem totalWeight_serialPrefix (init : SubState (HwReg X Z T))
    (step : Unit → SubInstrument ((Z × X) × HwReg X Z T) ((Z × X) × HwReg X Z T) Unit)
    (read : HwReg X Z T → Z → X) (h : ∀ t, (step t).branch () = MatrixMap.conj (hwPort read))
    (Ch : Set ((Z × X) × HwReg X Z T)) (k : ℕ) (hk : k ≤ P)
    {σ : Matrix ((Fin P → Z × X) × HwReg X Z T) ((Fin P → Z × X) × HwReg X Z T) ℂ}
    (hσ : σ.PosSemidef) :
    (hardware init step).totalWeight .instruments (fun _ ↦ diagMass Ch)
        (serialPrefix (wiresOf Z X) (fun _ ↦ ()) k hk) σ =
      ∑ j : Fin k, diagMass Ch (callInput (split (wiresOf Z X) (fun _ ↦ ()) (Fin.castLE hk j))
        (HwReg X Z T) (MatrixMap.conj ((hwPort (prefixRead read P j)).submatrix
          (tupleEquiv P Z X (HwReg X Z T)) (tupleEquiv P Z X (HwReg X Z T))) σ)) := by
  induction k with
  | zero => exact (totalWeight_pure _ _ _ _).trans (by simp)
  | succ k ih =>
    rw [serialPrefix_succ]
    erw [totalWeight_diagMass_bind₂ (hardware init step) _ (fun _ ↦ Ch) _ _ hσ]
    rw [ih (Nat.le_of_succ_le hk), Fin.sum_univ_castSucc,
      tsum_eq_single () fun b hb ↦ absurd (Subsingleton.elim b ()) hb]
    congr 1
    have hst := hardware_serialPrefix init step (fun _ ↦ ()) read k (Nat.le_of_succ_le hk) h
    rw [hst, wireCall]
    erw [totalWeight_diagMass_bind₂ (hardware init step) _ (fun _ ↦ Ch) _ _
      (show (MatrixMap.conj _ σ).PosSemidef from hσ.mul_mul_conjTranspose_same _)]
    erw [QuantumComp₂.query, totalWeight_queryBind]
    simp only [totalWeight_pure, tsum_zero, add_zero, totalWeight_act]
    rfl

end layer

/-! ## Diagonal masses through relabellings and partial traces -/

section mass

/-- The diagonal mass of the input of a call is the mass of the corresponding set of the full
register. -/
theorem diagMass_callInput {A J E D : Type} [Fintype A] [DecidableEq A] [Fintype J]
    [DecidableEq J] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] (ℓ : A ≃ J × E)
    (C : Set (J × D)) {τ : Matrix (A × D) (A × D) ℂ} (hτ : τ.PosSemidef) :
    diagMass C (callInput ℓ D τ) = diagMass {a | ((ℓ a.1).1, a.2) ∈ C} τ := by
  have hd : ∀ a, 0 ≤ (τ a a).re := fun a ↦ by
    have := hτ.diag_nonneg (i := a)
    exact (RCLike.nonneg_iff.mp this).1
  simp only [diagMass, callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
    SubInstrument.relabel_branch_apply, submatrix_apply, Complex.re_sum]
  have hs : ∀ q : J × D, C.indicator (fun q ↦ ENNReal.ofReal (∑ e : E,
      (τ ((queryEquivIn ℓ D).symm (q, e)) ((queryEquivIn ℓ D).symm (q, e))).re)) q =
        ∑ e : E, ({a | ((ℓ a.1).1, a.2) ∈ C}.indicator
          (fun a ↦ ENNReal.ofReal (τ a a).re)) ((queryEquivIn ℓ D).symm (q, e)) := by
    intro q
    by_cases hq : q ∈ C
    · rw [Set.indicator_of_mem hq]
      refine (ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hd _).trans
        (Finset.sum_congr rfl fun e _ ↦
          (Set.indicator_of_mem ?_ (fun a ↦ ENNReal.ofReal (τ a a).re)).symm)
      simpa [queryEquivIn] using hq
    · rw [Set.indicator_of_notMem hq]
      refine (Finset.sum_eq_zero fun e _ ↦
        Set.indicator_of_notMem ?_ (fun a ↦ ENNReal.ofReal (τ a a).re)).symm
      simpa [queryEquivIn] using hq
  rw [Finset.sum_congr rfl fun q _ ↦ hs q, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (queryEquivIn ℓ D).symm _ _ fun _ ↦ rfl

/-- The diagonal mass of a reindexed operator. -/
theorem diagMass_submatrix {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (C : Set β)
    (σ : Matrix β β ℂ) : diagMass (e ⁻¹' C) (σ.submatrix e e) = diagMass C σ := by
  simp only [diagMass]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end mass

/-! ## One batch layer against runtime 2 -/

section batch

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M']
  [DecidableEq M'] {P : ℕ}

/-- Decidable equality of a register beside the hardwired register, named so that instance search
on nested products stays small. -/
local instance (priority := high) prodHwDecEq {α M : Type} [DecidableEq α] [Fintype M]
    [DecidableEq M] : DecidableEq (α × HwReg X Z M) :=
  instDecidableEqProd

/-- The cells of `h` queried at a hidden address that is not hardwired. -/
def hHidSet (H : Set Z) (M : Type) [Fintype M] [DecidableEq M] : Set ((Z × X) × HwReg X Z M) :=
  {p | p.1.1 ∈ H ∧ p.2.2.1.1 p.1.1 = none}

/-- The input of the layer on the wire register is the input of the batch call. -/
theorem callInput_tuple {A E D : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] (ℓ : A ≃ ((Fin P → Z) × (Fin P → X)) × E)
    (ρ : Matrix (A × D) (A × D) ℂ) :
    (MatrixMap.traceRight ((Fin P → Z × X) × D) E ((SubInstrument.relabel
        (liftEquiv (ℓ.trans ((tupEquiv X Z P).symm.prodCongr (Equiv.refl E))) D)).branch ()
          ρ)).submatrix (tupleEquiv P Z X D).symm (tupleEquiv P Z X D).symm =
      callInput ℓ D ρ := by
  ext ⟨p, d⟩ ⟨p', d'⟩
  simp only [callInput, LinearMap.comp_apply, MatrixMap.traceRight_apply,
    SubInstrument.relabel_branch_apply, submatrix_apply]
  rfl

/-- **One lane mass of a layer.** The mass at wire `j` of a hidden `h`-address not hardwired,
after the wires below `j`, is the lane mass of `j` of the batch input. -/
theorem diagMass_wire (H : Set Z) {M : Type} [Fintype M] [DecidableEq M]
    (read : HwReg X Z M → (Fin P → Z) → Fin P → X) (j : Fin P)
    {σ : Matrix ((Fin P → Z × X) × HwReg X Z M) ((Fin P → Z × X) × HwReg X Z M) ℂ}
    (hσ : σ.PosSemidef) :
    diagMass (hHidSet H M) (callInput (split (wiresOf Z X) (fun _ ↦ ()) j) (HwReg X Z M)
        (MatrixMap.conj ((hwPort read).submatrix (tupleEquiv P Z X (HwReg X Z M))
          (tupleEquiv P Z X (HwReg X Z M))) σ)) =
      laneHidden H j (σ.submatrix (tupleEquiv P Z X (HwReg X Z M)).symm
        (tupleEquiv P Z X (HwReg X Z M)).symm) := by
  set e := tupleEquiv P Z X (HwReg X Z M)
  have hσ' : (σ.submatrix e.symm e.symm).PosSemidef := hσ.submatrix _
  rw [diagMass_callInput _ _
    (show (MatrixMap.conj _ σ).PosSemidef from hσ.mul_mul_conjTranspose_same _)]
  have hc : MatrixMap.conj ((hwPort read).submatrix e e) σ =
      (MatrixMap.conj (hwPort read) (σ.submatrix e.symm e.symm)).submatrix e e := by
    have h : (σ.submatrix e.symm e.symm).submatrix e e = σ := by
      ext; simp
    rw [MatrixMap.conj_apply, MatrixMap.conj_apply, ← submatrix_mul_equiv _ _ _ e,
      ← submatrix_mul_equiv _ _ _ e, h, conjTranspose_submatrix]
  have hset : {a : (Fin P → Z × X) × HwReg X Z M |
      (((split (wiresOf Z X) (fun _ ↦ ()) j) a.1).1, a.2) ∈ hHidSet H M} =
        e ⁻¹' laneHidSet H j := by
    ext a
    simp [hHidSet, laneHidSet, split, e, tupleEquiv]
  rw [hc, hset, diagMass_submatrix]
  exact laneHidden_conj_hwPort H j read hσ'

/-- **The weights of one batch layer.** Against runtime 2 with record ports, the hidden mass at
the ports satisfying `Q` of the expansion of a batch call is the sum of the lane masses of the
input of the call when the `h` port satisfies `Q`, and `0` otherwise. -/
theorem totalWeight_batchCmd_portMass [Nonempty X] [Nonempty Z] (m₀ : Finset S × M')
    (Q : (recHwSpec X Z S M').Port → Prop) [DecidablePred Q] (Hh : Set Z) (Hk Hk' : Set X)
    {A : QReg} (E : QReg) (ℓ : A ≃ (batchSpec X Z P).In () × E)
    {σ : Matrix (A × HwReg X Z (Finset S × M')) (A × HwReg X Z (Finset S × M')) ℂ}
    (hσ : σ.PosSemidef) :
    (runtimeR (X := X) (Z := Z) m₀).totalWeight .instruments (portMass Q Hh Hk Hk')
        (batchCmd S M' E ℓ) σ =
      if Q (hQ X Z S M') then
        ∑ j, laneHidden Hh j (callInput ℓ (HwReg X Z (Finset S × M')) σ) else 0 := by
  set H : Set Z := if Q (hQ X Z S M') then Hh else ∅
  have hC : (if Q (hQ X Z S M') then extHidSet (t := recSpec S M') Hh Hk Hk' (hQ X Z S M')
      else ∅) = hHidSet H (Finset S × M') := by
    by_cases hq : Q (hQ X Z S M')
    · simp only [hq, ↓reduceIte, H]
      rfl
    · simp only [hq, ↓reduceIte]
      refine (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_).symm
      have h1 := hp.1
      simp only [H, hq, ↓reduceIte] at h1
      exact h1
  have hR : (if Q (hQ X Z S M') then
      ∑ j, laneHidden Hh j (callInput ℓ (HwReg X Z (Finset S × M')) σ) else 0) =
        ∑ j, laneHidden H j (callInput ℓ (HwReg X Z (Finset S × M')) σ) := by
    by_cases hq : Q (hQ X Z S M')
    · simp only [hq, ↓reduceIte, H]
    · simp only [hq, ↓reduceIte, H]
      exact (Finset.sum_eq_zero fun j _ ↦ by simp [laneHidden, laneHidSet, diagMass]).symm
  rw [hR, portMass_eq_diagMass, batchCmd]
  erw [totalWeight_diagMass_bind₂ _ _ _ _ _ hσ]
  simp only [totalWeight_act, tsum_zero, add_zero]
  erw [totalWeight_hLift]
  rw [hC]
  refine (totalWeight_frameBlock (hOf X Z S M' (runtimeR (X := X) (Z := Z) m₀)) _ E _
    (fun _ ↦ hHidSet H (Finset S × M')) hσ).trans ?_
  have hτ : (MatrixMap.traceRight ((Fin P → Z × X) × HwReg X Z (Finset S × M')) E
      ((SubInstrument.relabel (liftEquiv (ℓ.trans ((tupEquiv X Z P).symm.prodCongr
        (Equiv.refl E))) (HwReg X Z (Finset S × M')))).branch () σ)).PosSemidef :=
    ((SubInstrument.relabel _).posSemidef_branch_apply () hσ).traceRight
  refine (totalWeight_serialPrefix (runtimeR (X := X) (Z := Z) m₀).init
    (fun _ ↦ (runtimeR (X := X) (Z := Z) m₀).step (hQ X Z S M')) readH2
    (fun _ ↦ runtime2_branch m₀ (.inl (.inl .h)) ()) _ P le_rfl hτ).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (diagMass_wire H _ j hτ).trans (congrArg (laneHidden H j) (callInput_tuple ℓ σ))

end batch

end Quantum.Parallel

end
