module

public import Proof.Quantum.Parallel.Labels

@[expose] public section

/-!
# The graded hybrid on the grouped runtimes

The grouped runtimes `round1R` and `roundR` differ, at a batch, only where some lane queries a
hidden cell of `h` that is not hardwired. The bound is on the norm of the difference of the
**whole batched operators**, with one bad-support union (`batchHidSet`), not a sum of `P`
scalar distances. Lanes may repeat addresses and the lane sets need not be disjoint; only the
union bound on masses (`batchHidden_le_sum`) is linear in the lanes.

* **Batch difference** (`tsum_batch_sub_le`): `‖(V₂ - V₁) σ‖² ≤ 4 · tr (D σ)`, with `D` the
  projector on `batchHidSet`, via `hwPort_sub_eq` with the tuple input.
* **Masses do not see the ports** (`diagMass_conj_hwPort`, `laneHidden_conj_hwPort`): a set of
  addresses and hardwired cells commutes with every port, so the mass of lane `j` is the same
  before the batch and after the lanes applied before it.
* **Kraus weights of the grouped runtimes** (`krausWeight_round_le`): `4` times the hidden mass at
  the old ports, `4` times the batch mass at the batch (`roundWeight`).
* **The graded hybrid** (`sqrt_win_round1R_le_graded`): square roots are taken once per quantum
  call, so once per **round** in a grouped program, while the read mass is summed over all calls.
* **Rounds summed** (`sqrt_win_round1R_le_total`, `uavg_win_round1R_le_total`): with at most `q`
  quantum calls on every path, Cauchy-Schwarz only over the rounds gives
  `√P₁ ≤ √P₂ + √(4 q μ) + √ν`, with `μ` the total batch mass. The averaged form takes bounds on
  the total *lane* mass (`roundLaneMass`), which is at least the batch mass.
-/

open Matrix
open IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w

namespace Quantum.Parallel

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

/-! ## Union of diagonal masses -/

/-- The diagonal mass of a finite union is at most the sum of the diagonal masses. -/
theorem diagMass_iUnion_le {α ι : Type} [Fintype α] [Fintype ι] (S : ι → Set α)
    (σ : Matrix α α ℂ) : diagMass (⋃ j, S j) σ ≤ ∑ j, diagMass (S j) σ := by
  simp only [diagMass]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ ⋃ j, S j
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
    rw [Set.indicator_of_mem ha]
    calc ENNReal.ofReal (σ a a).re = (S j).indicator (fun a ↦ ENNReal.ofReal (σ a a).re) a := by
          rw [Set.indicator_of_mem hj]
      _ ≤ _ := Finset.single_le_sum (f := fun j ↦ (S j).indicator
          (fun a ↦ ENNReal.ofReal (σ a a).re) a) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
  · rw [Set.indicator_of_notMem ha]
    exact zero_le

/-! ## The batch sets -/

section sets

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {M : Type}
  [Fintype M] [DecidableEq M]

/-- Lane `j` queries a hidden cell of `h` that is not hardwired. -/
def laneHidSet (Hh : Set Z) {P : ℕ} (j : Fin P) :
    Set (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) :=
  {p | p.1.1 j ∈ Hh ∧ p.2.2.1.1 (p.1.1 j) = none}

/-- **The batch set**: some lane queries a hidden cell of `h` that is not hardwired. It depends
on the addresses and the hardwired cells only. -/
def batchHidSet (Hh : Set Z) (P : ℕ) : Set (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) :=
  {p | ∃ j, p.1.1 j ∈ Hh ∧ p.2.2.1.1 (p.1.1 j) = none}

theorem batchHidSet_eq_iUnion (Hh : Set Z) (P : ℕ) :
    batchHidSet (X := X) (M := M) Hh P = ⋃ j, laneHidSet Hh j := by
  ext p
  simp [batchHidSet, laneHidSet]

/-- The mass of the inputs of a batch with lane `j` at a hidden cell not hardwired. -/
noncomputable def laneHidden (Hh : Set Z) {P : ℕ} (j : Fin P)
    (σ : Matrix (((Fin P → Z) × (Fin P → X)) × HwReg X Z M)
      (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (laneHidSet Hh j) σ

/-- **The batch mass**: the mass of the inputs of a batch with some lane at a hidden cell not
hardwired. -/
noncomputable def batchHidden (Hh : Set Z) (P : ℕ)
    (σ : Matrix (((Fin P → Z) × (Fin P → X)) × HwReg X Z M)
      (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) ℂ) : ℝ≥0∞ :=
  diagMass (batchHidSet Hh P) σ

/-- **The union bound**: the batch mass is at most the sum of the lane masses, even when lanes
repeat addresses. -/
theorem batchHidden_le_sum (Hh : Set Z) (P : ℕ)
    (σ : Matrix (((Fin P → Z) × (Fin P → X)) × HwReg X Z M)
      (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) ℂ) :
    batchHidden Hh P σ ≤ ∑ j, laneHidden Hh j σ := by
  rw [batchHidden, batchHidSet_eq_iUnion]
  exact diagMass_iUnion_le _ σ

/-- **Width zero**: the empty batch has no hidden mass. -/
theorem batchHidden_zero (Hh : Set Z)
    (σ : Matrix (((Fin 0 → Z) × (Fin 0 → X)) × HwReg X Z M)
      (((Fin 0 → Z) × (Fin 0 → X)) × HwReg X Z M) ℂ) :
    batchHidden Hh 0 σ = 0 :=
  le_antisymm ((batchHidden_le_sum Hh 0 σ).trans_eq (by simp)) zero_le

end sets

/-! ## The difference of the batched operators -/

section batch

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **The batch difference.** The batched `h` operators of runtime 2 and runtime 1 agree off the
batch set, so the weight of their difference is at most `4` times the batch mass. -/
theorem tsum_batch_sub_le {Hh : Set Z} (L : Hw X Z) (hLh : ∀ z, L.1 z ≠ none → z ∈ Hh) (P : ℕ)
    {σ : Matrix (((Fin P → Z) × (Fin P → X)) × HwReg X Z M)
      (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    ∑' _ : Unit, ENNReal.ofReal (MatrixMap.conj
      (hwPort (batchRead (readH2 (X := X) (Z := Z) (M := M)) P) -
        hwPort (batchRead (readH1 (M := M) L) P)) σ).trace.re ≤ 4 * batchHidden Hh P σ := by
  have hu : ∀ read : HwReg X Z M → (Fin P → Z) → Fin P → X,
      ∑ _ : Unit, (hwPort read)ᴴ * hwPort read = 1 := fun read ↦ by
    have h := Matrix.mem_unitaryGroup_iff'.mp (hwPort_mem_unitaryGroup read)
    rw [star_eq_conjTranspose] at h
    simpa using h
  refine tsum_ofReal_trace_conj_sub_le _ _ (hu _) (hu _) (batchHidSet Hh P)
    (fun _ ↦ hwPort_sub_eq _ _ _ (fun q q' h1 h2 ↦ by simp [batchHidSet, h1, h2])
      fun q hq ↦ funext fun j ↦ ?_) hσ
  have hj : ¬ (q.1.1 j ∈ Hh ∧ q.2.2.1.1 (q.1.1 j) = none) := fun h ↦ hq ⟨j, h⟩
  simp only [batchRead, readH2, readH1, hwView, hwView_or_eq (w := q.2.2.1.1) (a := q.1.1 j) hLh hj]

omit [Fintype M] [DecidableEq M] [AddCommGroup X] [AddCommGroup Z] in
/-- A matrix whose nonzero entries keep membership in `T` commutes with the projector on `T`. -/
theorem setProj_mul_comm_of {n : Type} [Fintype n] [DecidableEq n] (T : Set n)
    (K : Matrix n n ℂ) (hK : ∀ a' a, K a' a ≠ 0 → (a' ∈ T ↔ a ∈ T)) :
    setProj T * K = K * setProj T := by
  ext a' a
  rw [setProj, diagonal_mul, mul_diagonal]
  by_cases h : K a' a = 0
  · simp [h]
  · by_cases ha : a ∈ T
    · simp [ha, (hK a' a h).2 ha]
    · simp [ha, mt (hK a' a h).1 ha]

/-- **Masses of address-and-label sets are invariant under ports.** For a set that depends only on
the query address and the classical data of the register, conjugation by any port of the hardwired
runtime keeps its diagonal mass: the port changes only responses and database contents. -/
theorem diagMass_conj_hwPort {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    [AddCommGroup Y] (read : HwReg X Z M → A → Y) (T : Set ((A × Y) × HwReg X Z M))
    (hT : ∀ q q' : (A × Y) × HwReg X Z M, q.1.1 = q'.1.1 → q.2.2 = q'.2.2 → (q ∈ T ↔ q' ∈ T))
    {σ : Matrix ((A × Y) × HwReg X Z M) ((A × Y) × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    diagMass T (MatrixMap.conj (hwPort read) σ) = diagMass T σ := by
  have hC : setProj T * ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) =
      ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M) * setProj T := by
    refine setProj_mul_comm_of T _ fun p q h ↦ ?_
    obtain ⟨m', D', b'⟩ := p
    obtain ⟨m, D, b⟩ := q
    simp only [compressReg, kroneckerMap_apply] at h
    have hm : m' = m := by
      by_contra hne
      exact h (by rw [Matrix.one_apply_ne hne, zero_mul])
    have hb : b' = b := by
      by_contra hne
      exact h (by rw [Matrix.one_apply_ne hne, mul_zero, mul_zero])
    subst hm hb
    exact hT _ _ rfl rfl
  have hTab : setProj T * tableOracle read = tableOracle read * setProj T := by
    refine setProj_mul_comm_of T _ fun p q h ↦ ?_
    rw [tableOracle_apply] at h
    split_ifs at h with hpq
    · subst hpq
      exact hT _ _ rfl rfl
    · exact absurd rfl h
  have hU : setProj T * hwPort read = hwPort read * setProj T := by
    simp only [hwPort, ← Matrix.mul_assoc, hC]
    rw [Matrix.mul_assoc _ (setProj T), hTab, ← Matrix.mul_assoc, Matrix.mul_assoc _ (setProj T),
      hC, ← Matrix.mul_assoc]
  have hUU : (hwPort read)ᴴ * hwPort read = 1 := by
    have h := mem_unitaryGroup_iff'.mp (hwPort_mem_unitaryGroup read)
    rwa [star_eq_conjTranspose] at h
  have htr : (setProj T * (hwPort read * σ * (hwPort read)ᴴ)).trace = (setProj T * σ).trace := by
    rw [show setProj T * (hwPort read * σ * (hwPort read)ᴴ) =
        hwPort read * (setProj T * σ * (hwPort read)ᴴ) by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU]
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [MatrixMap.conj_apply, ← ofReal_trace_setProj_mul T hσ,
    ← ofReal_trace_setProj_mul T (hσ.mul_mul_conjTranspose_same _), htr]

/-- Lane sets depend only on the addresses and the hardwired cells. -/
theorem mem_laneHidSet_congr (Hh : Set Z) {P : ℕ} (j : Fin P)
    (q q' : ((Fin P → Z) × (Fin P → X)) × HwReg X Z M) (h1 : q.1.1 = q'.1.1)
    (h2 : q.2.2 = q'.2.2) : q ∈ laneHidSet Hh j ↔ q' ∈ laneHidSet Hh j := by
  simp [laneHidSet, h1, h2]

/-- **A lane mass does not see the other lanes.** Conjugation by any port on the batch register,
in particular by the lanes applied before lane `j`, keeps the mass of lane `j`. -/
theorem laneHidden_conj_hwPort (Hh : Set Z) {P : ℕ} (j : Fin P)
    (read : HwReg X Z M → (Fin P → Z) → Fin P → X)
    {σ : Matrix (((Fin P → Z) × (Fin P → X)) × HwReg X Z M)
      (((Fin P → Z) × (Fin P → X)) × HwReg X Z M) ℂ} (hσ : σ.PosSemidef) :
    laneHidden Hh j (MatrixMap.conj (hwPort read) σ) = laneHidden Hh j σ :=
  diagMass_conj_hwPort read _ (mem_laneHidSet_congr Hh j) hσ

end batch

/-! ## The grouped runtimes -/

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M']
  [DecidableEq M']

section weights

variable (S M') in
/-- The weights of the grouped hybrid: the hidden mass at the ports of runtime 2 (`0` at the
record ports) and the batch mass at the batch. -/
noncomputable def roundWeight (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := batchSpec X Z P)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (extWeight (t := recSpec S M') (hiddenMass Hh Hk Hk')) fun _ ↦ batchHidden Hh P

variable (S M') in
/-- The weights of the quantum calls: the hidden mass at the sponge ports, the batch mass at the
batch, `0` at the classical ports. -/
noncomputable def roundQMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := batchSpec X Z P)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun _ ↦ batchHidden Hh P

variable (S M') in
/-- The lane masses of the quantum calls: the hidden mass at the sponge ports, the sum of the lane
masses at the batch, `0` at the classical ports. -/
noncomputable def roundLaneMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :=
  sumWeight (s := recHwSpec X Z S M') (t := batchSpec X Z P)
    (D := QReg.of (HwReg X Z (Finset S × M')))
    (spongeMass (S := S) (M' := M') Hh Hk Hk') fun _ σ ↦ ∑ j, laneHidden Hh j σ

theorem roundQMass_eq (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) :
    roundQMass S M' P Hh Hk Hk' = fun i σ ↦
      if roundCls X Z S M' P i then 0 else roundWeight S M' P Hh Hk Hk' i σ := by
  funext i σ
  rcases i with i | u
  · exact congrFun (congrFun (spongeMass_eq (S := S) (M' := M') Hh Hk Hk') i) σ
  · rfl

theorem roundQMass_le_roundLaneMass (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X)
    (i : (roundSpec X Z S M' P).Port) (σ) :
    roundQMass S M' P Hh Hk Hk' i σ ≤ roundLaneMass S M' P Hh Hk Hk' i σ := by
  rcases i with i | u
  · exact le_rfl
  · exact batchHidden_le_sum Hh P σ

/-- A Kraus weight of a difference of extended Kraus operators at an old port. -/
theorem krausWeight_sumKraus_sub_inl {s t : QuantumOracleSpec.{0, 0}} {D : QReg}
    (U W : ∀ i, s.Result i → Matrix (s.Out i × D) (s.In i × D) ℂ)
    (K K' : ∀ j, t.Result j → Matrix (t.Out j × D) (t.In j × D) ℂ)
    (i : s.Port) (σ : Matrix (s.In i × D) (s.In i × D) ℂ) :
    krausWeight (fun i r ↦ sumKraus U K i r - sumKraus W K' i r) (.inl i) σ =
      krausWeight (fun i r ↦ U i r - W i r) i σ :=
  rfl

/-- A Kraus weight at an added port of an extended signature. -/
theorem krausWeight_sum_inr {s t : QuantumOracleSpec.{0, 0}} {D : QReg}
    (F : ∀ i, (s.sum t).Result i → Matrix ((s.sum t).Out i × D) ((s.sum t).In i × D) ℂ)
    (j : t.Port) (σ : Matrix (t.In j × D) (t.In j × D) ℂ) :
    krausWeight F (.inr j) σ = ∑' r, ENNReal.ofReal (MatrixMap.conj (F (.inr j) r) σ).trace.re :=
  rfl

theorem roundWeight_inl (P : ℕ) (Hh : Set Z) (Hk Hk' : Set X) (i : (recHwSpec X Z S M').Port)
    (σ : Matrix ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M')))
      ((recHwSpec X Z S M').In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ) :
    roundWeight S M' P Hh Hk Hk' (.inl i) σ =
      extWeight (t := recSpec S M') (hiddenMass Hh Hk Hk') i σ :=
  rfl

variable [Nonempty X] [Nonempty Z]

/-- **The Kraus weights of the grouped hybrid**: at most `4` times `roundWeight`. -/
theorem krausWeight_round_le {Hh : Set Z} {Hk Hk' : Set X} (P : ℕ) (L : Hw X Z)
    (m₀ : Finset S × M') (hL : Covers L Hh Hk Hk') (i : (roundSpec X Z S M' P).Port)
    {σ : Matrix ((roundSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M')))
      ((roundSpec X Z S M' P).In i × QReg.of (HwReg X Z (Finset S × M'))) ℂ}
    (hσ : σ.PosSemidef) :
    krausWeight (fun i r ↦ roundKraus2 X Z S M' P m₀ i r - roundKraus1 X Z S M' P L m₀ i r) i σ ≤
      4 * roundWeight S M' P Hh Hk Hk' i σ := by
  rcases i with i | u
  · refine (krausWeight_sumKraus_sub_inl (s := recHwSpec X Z S M') (t := batchSpec X Z P)
      (D := QReg.of (HwReg X Z (Finset S × M'))) _ _ _ _ i σ).trans_le ?_
    have h := krausWeight_le_hidden_extend (t := recSpec S M') L m₀ hL
      (fun T m ↦ recKraus (X := X) (Z := Z) T m) i hσ
    exact h.trans_eq (congrArg (4 * ·) (roundWeight_inl P Hh Hk Hk' i σ).symm)
  · refine (krausWeight_sum_inr (s := recHwSpec X Z S M') (t := batchSpec X Z P) _ u σ).trans_le ?_
    exact tsum_batch_sub_le L hL.1 P hσ

end weights

variable [Nonempty X] [Nonempty Z]

variable {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ] {Hh : Set Z} {Hk Hk' : Set X}

/-- **The grouped graded hybrid.** `√P₁ ≤ √P₂ + ∑ₙ √(4 μₙ) + √ν`, where `μₙ` is the weight of the
`n`-th quantum call (a batch, or a scalar sponge call) of the run against `roundR`, and `ν` the read
mass summed over all calls. Program and record ports cost nothing. -/
theorem sqrt_win_round1R_le_graded (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (roundSpec X Z S M' P) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) :
    (round1R X Z P L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (roundR X Z P m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        ∑' n, (4 * kindWeight (roundR X Z P m₀) I (roundCls X Z S M' P)
          (roundWeight S M' P Hh Hk Hk') x
            (ρ.matrix ⊗ₖ (roundR X Z P m₀).init.matrix) n) ^ (2⁻¹ : ℝ) +
        (roundR X Z P m₀).totalWeight I (roundReadMass P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (roundR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  have h := rpow_inv_two_outcomeLawWith_le_graded I (initHw X Z m₀)
    (roundR_branch P m₀) (round1R_branch P L m₀)
    (cls := roundCls X Z S M' P) (κ := hwLab) (F := roundLabMap S M' P)
    (S := roundHidSet S M' P Hh Hk Hk') (hwLab_roundKraus2 P m₀) (hwLab_roundKraus1 P L m₀)
    (roundKraus_eq_of_not_mem_roundHidSet P L m₀ hL) (hwEmpty X Z) (querySupportedOn_initHw m₀)
    x ρ f hE
  rw [clsMass_roundHidSet] at h
  refine h.trans (add_le_add (add_le_add le_rfl
    (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
  refine le_of_le_of_eq ?_ (kindWeight_const_mul (roundR X Z P m₀) I (roundCls X Z S M' P)
    (w := roundWeight S M' P Hh Hk Hk') 4 x _ n)
  exact kindWeight_mono _ I _ (fun i σ hσ ↦ krausWeight_round_le P L m₀ hL i hσ) x
    (ρ.prod (roundR X Z P m₀).init).posSemidef n

/-- **Rounds summed.** With at most `q` quantum calls on every path (`q` rounds of a grouped
program), Cauchy-Schwarz over the rounds only: `√P₁ ≤ √P₂ + √(4 q μ) + √ν`, with `μ` the total
batch mass. -/
theorem sqrt_win_round1R_le_total (P : ℕ) (L : Hw X Z) (m₀ : Finset S × M')
    (hL : Covers L Hh Hk Hk') (x : QuantumComp Λ (roundSpec X Z S M' P) Xf A) (ρ : SubState A)
    (f : (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : IFreeM.IsChargeBound x (portCharge fun i ↦ if roundCls X Z S M' P i then 0 else 1) q) :
    (round1R X Z P L m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) ≤
      (roundR X Z P m₀).evalDistMap I x ρ f E ^ (2⁻¹ : ℝ) +
        (4 * (q * (roundR X Z P m₀).totalWeight I (roundQMass S M' P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (roundR X Z P m₀).init.matrix))) ^ (2⁻¹ : ℝ) +
        (roundR X Z P m₀).totalWeight I (roundReadMass P Hh Hk Hk') x
          (ρ.matrix ⊗ₖ (roundR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
  refine (sqrt_win_round1R_le_graded I P L m₀ hL x ρ f hE).trans
    (add_le_add (add_le_add le_rfl ((tsum_rpow_kindWeight_le (roundR X Z P m₀) I _ x hq
      _ 4).trans_eq ?_)) le_rfl)
  rw [roundQMass_eq, mul_left_comm]
  rfl

/-- The total weight is monotone in the weight on positive semidefinite inputs. -/
theorem totalWeight_mono_weight {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec)
    {w w' : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞}
    (h : ∀ i σ, σ.PosSemidef → w i σ ≤ w' i σ) (x : QuantumComp Λ spec Xf A)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤ R.totalWeight I w' x ρ :=
  tsum_le_tsum fun j ↦ R.queryWeight_mono I h x hρ j

/-- The total batch mass is at most the total lane mass. -/
theorem totalWeight_roundQMass_le (P : ℕ) (m₀ : Finset S × M')
    (x : QuantumComp Λ (roundSpec X Z S M' P) Xf A) {ρ : Matrix (A × QReg.of (HwReg X Z
      (Finset S × M'))) (A × QReg.of (HwReg X Z (Finset S × M'))) ℂ} (hρ : ρ.PosSemidef) :
    (roundR X Z P m₀).totalWeight I (roundQMass S M' P Hh Hk Hk') x ρ ≤
      (roundR X Z P m₀).totalWeight I (roundLaneMass S M' P Hh Hk Hk') x ρ :=
  totalWeight_mono_weight I _ (fun i σ _ ↦ roundQMass_le_roundLaneMass P Hh Hk Hk' i σ) x hρ

/-- **Rounds summed, averaged over the table.** If the averaged total lane mass is at most `μ`
and the averaged read mass at most `ν`, then `E P₁ ≤ (√(E P₂) + √(4 q μ) + √ν)²`. -/
theorem uavg_win_round1R_le_total {Θ : Type*} [Fintype Θ] (P : ℕ) (L : Θ → Hw X Z)
    (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X) (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (roundSpec X Z S M' P) Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ)
      (portCharge fun i ↦ if roundCls X Z S M' P i then 0 else 1) q)
    (μ ν : ℝ≥0∞)
    (hμ : uavg (fun θ ↦ (roundR X Z P m₀).totalWeight I
      (roundLaneMass S M' P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (roundR X Z P m₀).init.matrix)) ≤ μ)
    (hν : uavg (fun θ ↦ (roundR X Z P m₀).totalWeight I
      (roundReadMass P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
        ((ρ θ).matrix ⊗ₖ (roundR X Z P m₀).init.matrix)) ≤ ν) :
    uavg (fun θ ↦ (round1R X Z P (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (roundR X Z P m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        (4 * (q * μ)) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)) ^ 2 := by
  set T : Θ → ℝ≥0∞ := fun θ ↦ (roundR X Z P m₀).totalWeight I
    (roundLaneMass S M' P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
      ((ρ θ).matrix ⊗ₖ (roundR X Z P m₀).init.matrix) with hT
  have hz : ∀ (c : ℝ≥0∞), ∑' n : ℕ, (4 * if n = 0 then c else 0) ^ (2⁻¹ : ℝ) =
      (4 * c) ^ (2⁻¹ : ℝ) := fun c ↦ by
    rw [tsum_eq_single 0 fun n hn ↦ by
      simp [hn, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]]
    simp
  have hθ : ∀ θ, (round1R X Z P (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) ≤
      (roundR X Z P m₀).evalDistMap I (x θ) (ρ θ) (f θ) E ^ (2⁻¹ : ℝ) +
        ∑' n : ℕ, (4 * if n = 0 then (q : ℝ≥0∞) * T θ else 0) ^ (2⁻¹ : ℝ) +
        (roundR X Z P m₀).totalWeight I (roundReadMass P (Hhθ θ) (Hkθ θ) (Hk'θ θ)) (x θ)
          ((ρ θ).matrix ⊗ₖ (roundR X Z P m₀).init.matrix) ^ (2⁻¹ : ℝ) := by
    intro θ
    rw [hz]
    refine (sqrt_win_round1R_le_total I P (L θ) m₀ (hL θ) (x θ) (ρ θ) (f θ) hE q (hq θ)).trans
      (add_le_add (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num))) le_rfl)
    gcongr
    exact totalWeight_roundQMass_le I P m₀ (x θ) ((ρ θ).prod (roundR X Z P m₀).init).posSemidef
  refine (uavg_le_of_hybrid_graded _ _ _ _ hθ).trans ?_
  have hu : ∀ n : ℕ, uavg (fun θ ↦ if n = 0 then (q : ℝ≥0∞) * T θ else 0) =
      if n = 0 then (q : ℝ≥0∞) * uavg T else 0 := fun n ↦ by
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte, uavg_const_mul]
    · simp [hn, uavg]
  simp only [hu, hz]
  exact pow_le_pow_left₀ zero_le (add_le_add (add_le_add le_rfl
    (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ zero_le)
      zero_le) (by norm_num)))
    (ENNReal.rpow_le_rpow hν (by norm_num))) 2

end Quantum.Parallel

end
