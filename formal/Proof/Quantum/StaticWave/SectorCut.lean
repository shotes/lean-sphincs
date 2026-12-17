module

public import Proof.Quantum.StaticWave.Sector
public import Proof.Quantum.StaticWave.Partition

@[expose] public section

/-!
# The partition of the decompressed table on `A` into sectors

For a finite set `A : Finset Z` of `h` cells, the sectors `secSet M A (extendFn A f)`,
`f : ↥A → X`, partition the event `partSet M A none` "every `h` cell in `A` holds a value"
(`partSet`, `secPartition`):

* **Split** (`hwDecProj_none_eq_sum`, `wt_ecut_none_eq_tsum`): the projector on `partSet none` is
  the sum of the sector projectors (the diagonal indicators are disjoint and cover it), so the
  weight of `none` is the sum of the sector weights.
* **Compatibility with the pruned game** (`compatible`): a partition cut commutes with local
  operations, direct sponge calls, signing requests and final suffixes whose calls have zero
  charge under any `κ` with `κ i = 0 → OffSector A i` (`preserves_run₂_ecut`), and with the
  `retain` of sets invariant off `A`.
* **The initial state** (`ecut_none_init`): `none` fixes every substate of the form
  `σ ⊗ init` of `runtimeR`; its decompressed table is a total function.
-/

open Matrix IPFunctor
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.StaticWave.Sector

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly Stopped Private

/-! ## Zero-charge runs commute -/

section runs

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {Ω : QReg → Type w}

/-- A program of zero charge calls only ports of zero charge, from every operator. -/
theorem forallQueries_of_charge_zero (R : QuantumRuntime spec) (κ : spec.Port → ℕ) {A : QReg}
    {x : QuantumComp L spec Ω A} {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hx : IFreeM.IsChargeBound x (portCharge κ) 0) :
    R.ForallQueries I (fun i _ _ ↦ κ i = 0) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind B o k ih =>
    exact fun b ↦ ih b ((isChargeBound_portCharge_primBind_iff κ o k 0).mp hx b)
  | queryBind B i E ℓ k ih =>
    obtain ⟨h₁, h₂⟩ := (isChargeBound_portCharge_queryBind_iff κ i E ℓ k 0).mp hx
    have hi : κ i = 0 := Nat.le_zero.mp h₁
    refine ⟨hi, fun r ↦ ih r ?_⟩
    have h := h₂ r
    rwa [hi] at h

/-- **A run of zero charge commutes with `conj Q`** when every port of zero charge does. -/
theorem run_branch_conj_of_charge_zero (R : QuantumRuntime spec) (Q : Matrix R.D R.D ℂ)
    (κ : spec.Port → ℕ)
    (hc : ∀ i, κ i = 0 → ∀ r, (R.step i).branch r ∘ₗ
      (MatrixMap.conj Q).amplifyLeft (spec.In i) =
        (MatrixMap.conj Q).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r)
    {A : QReg} (x : QuantumComp L spec Ω A) (hx : IFreeM.IsChargeBound x (portCharge κ) 0)
    (p : Σ u, Ω u) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    (R.run I x).branch p ((MatrixMap.conj Q).amplifyLeft A ρ) =
      (MatrixMap.conj Q).amplifyLeft p.1 ((R.run I x).branch p ρ) := by
  classical
  let s' : ∀ i, SubInstrument (spec.In i × R.D) (spec.Out i × R.D) (spec.Result i) :=
    fun i ↦ if κ i = 0 then R.step i else SubInstrument.fail
  have hs' : ∀ i, κ i = 0 → s' i = R.step i := fun i hi ↦ ite_eq_left hi
  have hsn : ∀ i, ¬κ i = 0 → s' i = SubInstrument.fail := fun i hi ↦ ite_eq_right hi
  let R' : QuantumRuntime spec := ⟨R.D, R.init, s'⟩
  have hrun : ∀ σ, (R.run I x).branch p σ = (R'.run I x).branch p σ := fun σ ↦
    run_branch_apply_eq_of_forallQueries (D := R.D) (σ₁ := R.init) (σ₂ := R.init)
      (s₁ := R.step) (s₂ := s') I (fun i E σ hσ r ↦ by rw [hs' i hσ])
      (forallQueries_of_charge_zero I R κ hx) p
  have hcomm : ∀ i r, (R'.step i).branch r ∘ₗ (MatrixMap.conj Q).amplifyLeft (spec.In i) =
      (MatrixMap.conj Q).amplifyLeft (spec.Out i) ∘ₗ (R'.step i).branch r := by
    intro i r
    change (s' i).branch r ∘ₗ _ = _ ∘ₗ (s' i).branch r
    by_cases hi : κ i = 0
    · rw [hs' i hi]
      exact hc i hi r
    · rw [hsn i hi]
      change (0 : MatrixMap _ _) ∘ₗ _ = _ ∘ₗ (0 : MatrixMap _ _)
      rw [LinearMap.zero_comp, LinearMap.comp_zero]
  rw [hrun, hrun]
  exact LinearMap.congr_fun (intertwines_run (R₁ := R') (R₂ := R') (V := MatrixMap.conj Q) I
    hcomm x p) ρ

/-- **A two-register run of zero charge commutes with `conj Q`.** -/
theorem run₂_branch_conj_of_charge_zero (R : QuantumRuntime spec) (Q : Matrix R.D R.D ℂ)
    (κ : spec.Port → ℕ)
    (hc : ∀ i, κ i = 0 → ∀ r, (R.step i).branch r ∘ₗ
      (MatrixMap.conj Q).amplifyLeft (spec.In i) =
        (MatrixMap.conj Q).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r)
    {A B : QReg} {α : Type w} (x : QuantumComp₂ L spec A B α)
    (hx : IFreeM.IsChargeBound x (portCharge κ) 0) (a : α)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    (R.run₂ I x).branch a (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) ρ) =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Q) ((R.run₂ I x).branch a ρ) := by
  have h := run_branch_conj_of_charge_zero I R Q κ hc x hx ⟨B, rfl, a⟩ ρ
  rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj] at h
  rw [branch_run₂]
  exact h

/-- A framed local operation commutes with every `conj (1 ⊗ Q)`. -/
theorem frame_branch_conj {A : QReg} (o : L.Op A) {D : QReg} (Q : Matrix D D ℂ)
    (b : L.Outcome o) (ρ : Matrix (A × D) (A × D) ℂ) :
    ((I o).frame D).branch b (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) ρ) =
      MatrixMap.conj ((1 : Matrix (L.next o b) (L.next o b) ℂ) ⊗ₖ Q)
        (((I o).frame D).branch b ρ) := by
  have e := LinearMap.congr_fun
    (MatrixMap.amplify_comp_amplifyLeft ((I o).branch b) (MatrixMap.conj Q)) ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj] at e
  exact e

end runs

/-! ## The partition sets -/

section sets

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] {M : Type}

/-- The table on `Z` extending `f : ↥A → X` by `0` off `A`. -/
def extendFn (A : Finset Z) (f : ↥A → X) : Z → X :=
  fun z ↦ if hz : z ∈ A then f ⟨z, hz⟩ else 0

theorem extendFn_of_mem {A : Finset Z} (f : ↥A → X) {z : Z} (hz : z ∈ A) :
    extendFn A f z = f ⟨z, hz⟩ := by
  simp [extendFn, hz]

/-- **The partition events** on database triples: `some f` is the sector of the table `f` on
`A`, `none` the event that every `h` cell in `A` holds a value. -/
def partEvent (A : Finset Z) : Option (↥A → X) → DbReg X Z → Prop
  | some f => SecEvent A (extendFn A f)
  | none => fun D ↦ ∀ z ∈ A, (D.1 z).isSome

instance partEvent.instDecidablePred (A : Finset Z) (i : Option (↥A → X)) :
    DecidablePred (partEvent A i) :=
  match i with
  | some f => inferInstanceAs (DecidablePred (SecEvent A (extendFn A f)))
  | none => fun D ↦ inferInstanceAs (Decidable (∀ z ∈ A, (D.1 z).isSome))

variable (M) in
/-- **The partition sets** of the hardwired register. -/
def partSet (A : Finset Z) (i : Option (↥A → X)) : Set (HwReg X Z M) :=
  {s | partEvent A i s.1}

instance partSet.instDecidablePred (A : Finset Z) (i : Option (↥A → X)) :
    DecidablePred (· ∈ partSet M A i) :=
  fun s ↦ inferInstanceAs (Decidable (partEvent A i s.1))

theorem mem_partSet_some {A : Finset Z} {f : ↥A → X} {s : HwReg X Z M} :
    s ∈ partSet M A (some f) ↔ ∀ z (hz : z ∈ A), s.1.1 z = some (f ⟨z, hz⟩) := by
  refine forall_congr' fun z ↦ forall_congr' fun hz ↦ ?_
  rw [extendFn_of_mem f hz]

theorem mem_partSet_none {A : Finset Z} {s : HwReg X Z M} :
    s ∈ partSet M A none ↔ ∀ z ∈ A, (s.1.1 z).isSome :=
  Iff.rfl

/-- Every partition event looks only at the `h` cells in `A`. -/
theorem onA_partEvent (A : Finset Z) : ∀ i : Option (↥A → X), OnA A (partEvent A i)
  | some f => onA_secEvent A (extendFn A f)
  | none => fun D D' hD ↦ forall₂_congr fun z hz ↦ by rw [hD z hz]

end sets

/-! ## The partition -/

section partition

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **The projector on `none` is the sum of the sector projectors.** -/
theorem hwDecProj_none_eq_sum (A : Finset Z) :
    hwDecProj (partSet M A none) = ∑ f : ↥A → X, hwDecProj (partSet M A (some f)) := by
  have hdiag : (diagonal fun s : HwReg X Z M ↦ if s ∈ partSet M A none then (1 : ℂ) else 0) =
      ∑ f : ↥A → X, diagonal fun s : HwReg X Z M ↦
        if s ∈ partSet M A (some f) then (1 : ℂ) else 0 := by
    ext s s'
    rw [Matrix.sum_apply]
    by_cases hss : s = s'
    · subst hss
      simp only [diagonal_apply_eq]
      by_cases hs : s ∈ partSet M A none
      · have hs' := mem_partSet_none.mp hs
        let f₀ : ↥A → X := fun z ↦ (s.1.1 z.1).get (hs' z.1 z.2)
        have hf₀ : s ∈ partSet M A (some f₀) :=
          mem_partSet_some.mpr fun z hz ↦ (Option.some_get _).symm
        rw [Finset.sum_eq_single f₀]
        · simp [hs, hf₀]
        · intro f _ hne
          have hnot : s ∉ partSet M A (some f) := fun hf ↦ hne (funext fun z ↦ by
            have e₁ := mem_partSet_some.mp hf z.1 z.2
            have e₂ := mem_partSet_some.mp hf₀ z.1 z.2
            exact Option.some_injective _ (e₁.symm.trans e₂))
          simp [hnot]
        · exact fun h ↦ absurd (Finset.mem_univ f₀) h
      · have hnot : ∀ f, s ∉ partSet M A (some f) := fun f hf ↦ hs (mem_partSet_none.mpr
          fun z hz ↦ by rw [mem_partSet_some.mp hf z hz]; rfl)
        simp [hs, hnot]
    · rw [diagonal_apply_ne _ hss]
      refine (Finset.sum_eq_zero fun f _ ↦ ?_).symm
      rw [diagonal_apply_ne _ hss]
  unfold hwDecProj
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The weight of a decompressed event is the trace of its projector against the substate. -/
theorem wt_ecut_eq (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) :
    Cut.wt (ecut E ρ) =
      ENNReal.ofReal (((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) * ρ.matrix).trace.re := by
  rw [Cut.wt, ecut_matrix, MatrixMap.trace_conj_apply, one_kron_hwDecProj_herm,
    one_kron_hwDecProj_idem]

theorem trace_re_one_kron_hwDecProj_nonneg (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) :
    0 ≤ (((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) * ρ.matrix).trace.re := by
  have h := (ρ.posSemidef.mul_mul_conjTranspose_same
    ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)).trace_re_nonneg
  rwa [← MatrixMap.conj_apply, MatrixMap.trace_conj_apply, one_kron_hwDecProj_herm,
    one_kron_hwDecProj_idem] at h

/-- **Split**: the weight of `none` is the sum of the sector weights. -/
theorem wt_ecut_none_eq_tsum (A : Finset Z) (ρ : SubState (B × HwReg X Z M)) :
    Cut.wt (ecut (partSet M A none) ρ) = ∑' f : ↥A → X, Cut.wt (ecut (partSet M A (some f)) ρ) := by
  have hkron : (1 : Matrix B B ℂ) ⊗ₖ (∑ f : ↥A → X, hwDecProj (partSet M A (some f))) =
      ∑ f : ↥A → X, (1 : Matrix B B ℂ) ⊗ₖ hwDecProj (partSet M A (some f)) := by
    ext a b
    simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [tsum_fintype, wt_ecut_eq, hwDecProj_none_eq_sum, hkron, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum,
    ENNReal.ofReal_sum_of_nonneg fun f _ ↦ trace_re_one_kron_hwDecProj_nonneg _ ρ]
  exact Finset.sum_congr rfl fun f _ ↦ (wt_ecut_eq _ ρ).symm

variable (M) in
/-- **The partition of the decompressed table on `A` into sectors**: `some f` cuts the sector of
the table `f` on `A`, `none` the event that every `h` cell in `A` holds a value. -/
noncomputable def secPartition (A : Finset Z) :
    Cut.Partition (QReg.of (HwReg X Z M)) (↥A → X) where
  cut i ρ := ecut (partSet M A i) ρ
  split ρ := wt_ecut_none_eq_tsum A ρ

theorem secPartition_cut (A : Finset Z) (i : Option (↥A → X)) {B : QReg}
    (ρ : SubState (B × QReg.of (HwReg X Z M))) :
    (secPartition M A).cut i ρ = ecut (partSet M A i) ρ :=
  rfl

/-- The sector cut of the partition is the sector of the extended table. -/
theorem secPartition_cut_some (A : Finset Z) (f : ↥A → X) {B : QReg}
    (ρ : SubState (B × QReg.of (HwReg X Z M))) :
    (secPartition M A).cut (some f) ρ = cut A (extendFn A f) ρ :=
  rfl

/-! ### The initial state -/

/-- The decompressed projector of an event containing the total tables fixes the empty
databases. -/
theorem hwDecProj_mul_single_empty (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (hE : ∀ s : HwReg X Z M, (∀ z, s.1.1 z ≠ none) → s ∈ E) (b : Hw X Z × M) :
    hwDecProj E * Matrix.single (((Database.empty, Database.empty, Database.empty), b) :
      HwReg X Z M) ((Database.empty, Database.empty, Database.empty), b) 1 =
      Matrix.single ((Database.empty, Database.empty, Database.empty), b)
        ((Database.empty, Database.empty, Database.empty), b) 1 := by
  set s₀ : HwReg X Z M := ((Database.empty, Database.empty, Database.empty), b)
  have hCC := compressReg_mul_self (X := X) (Z := Z) (M := M)
  have hD : (diagonal fun s : HwReg X Z M ↦ if s ∈ E then (1 : ℂ) else 0) *
      (compressReg X Z M * Matrix.single s₀ s₀ 1) = compressReg X Z M * Matrix.single s₀ s₀ 1 := by
    ext x y
    rw [diagonal_mul]
    by_cases hx : x ∈ E
    · simp only [hx, ↓reduceIte, one_mul]
    · have h0 : compressReg X Z M x s₀ = 0 := by
        have hnb : ¬ ∀ z, x.1.1 z ≠ none := fun h ↦ hx (hE x h)
        simp only [compressReg, compressDbs, kroneckerMap_apply, s₀, compressAll_apply_empty,
          hnb, ↓reduceIte, zero_mul]
      have h1 : (compressReg X Z M * Matrix.single s₀ s₀ (1 : ℂ) :
          Matrix (HwReg X Z M) (HwReg X Z M) ℂ) x y = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.single_apply]
        split_ifs with hj
        · rw [← hj.1, h0, zero_mul]
        · rw [mul_zero]
      rw [h1, mul_zero]
  rw [hwDecProj, Matrix.mul_assoc, Matrix.mul_assoc, hD, ← Matrix.mul_assoc, hCC, Matrix.one_mul]

/-- **`none` fixes the initial state of `runtimeR`**: the decompressed table of the empty
databases is a total function. -/
theorem ecut_none_init {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M']
    [DecidableEq M'] [Nonempty X] [Nonempty Z] (m₀ : Finset S × M') (A : Finset Z)
    (σ : Matrix B B ℂ) (ρ : SubState (B × HwReg X Z (Finset S × M')))
    (hρ : ρ.matrix = σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) :
    ecut (partSet (Finset S × M') A none) ρ = ρ := by
  refine SubState.ext ?_
  set s₀ : HwReg X Z (Finset S × M') :=
    ((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀)
  have hinit : (runtimeR (X := X) (Z := Z) m₀).init.matrix = Matrix.single s₀ s₀ 1 :=
    SubState.matrix_basis s₀
  have hP := hwDecProj_mul_single_empty (partSet (Finset S × M') A none)
    (fun s hs ↦ mem_partSet_none.mpr fun z _ ↦ Option.isSome_iff_ne_none.mpr (hs z))
    (hwEmpty X Z, m₀)
  have hP' : Matrix.single s₀ s₀ 1 * hwDecProj (partSet (Finset S × M') A none) =
      Matrix.single s₀ s₀ 1 := by
    have h := congrArg conjTranspose hP
    rwa [conjTranspose_mul, conjTranspose_hwDecProj, conjTranspose_single, star_one] at h
  have key : MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj (partSet (Finset S × M') A none))
      (σ ⊗ₖ Matrix.single s₀ s₀ 1) = σ ⊗ₖ Matrix.single s₀ s₀ 1 := by
    rw [MatrixMap.conj_apply, one_kron_hwDecProj_herm, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hP, hP']
  rw [ecut_matrix, hρ, hinit]
  exact key

end partition

/-! ## Compatibility with the pruned game -/

section compat

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]

/-- The steps of zero charge commute with every decompressed event on `A`. -/
theorem runtimeR_step_comm_of_charge (m₀ : Finset S × M) {A : Finset Z}
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffSector (Finset S × M) A i)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {F : DbReg X Z → Prop}
    (hF : OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1) (i : (recHwSpec X Z S M).Port) (hi : κ i = 0)
    (r : (recHwSpec X Z S M).Result i) :
    ((runtimeR m₀).step i).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).In i) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).Out i) ∘ₗ
        ((runtimeR m₀).step i).branch r :=
  runtimeR_step_comm_hwDecProj m₀ E hF hE i (hκ i hi) r

/-- **A zero-charge two-register run of `runtimeR` preserves every decompressed event on `A`.** -/
theorem preserves_run₂_ecut (m₀ : Finset S × M) {A : Finset Z}
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffSector (Finset S × M) A i)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {F : DbReg X Z → Prop}
    (hF : OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1) {B C : QReg} {β : Type}
    (x : QComp (recHwSpec X Z S M) B C β) (hx : IFreeM.IsChargeBound x (portCharge κ) 0)
    (a : β) (ρ : SubState (B × HwReg X Z (Finset S × M))) :
    ((runtimeR m₀).run₂ .instruments x).post (ecut E ρ) a =
      ecut E (((runtimeR m₀).run₂ .instruments x).post ρ a) :=
  SubState.ext (run₂_branch_conj_of_charge_zero LocalSig.Interp.instruments (runtimeR m₀)
    (hwDecProj E) κ (runtimeR_step_comm_of_charge m₀ κ hκ E hF hE) x hx a ρ.matrix)

/-- **The partition preserves zero-charge runs of `runtimeR`** (signing requests, suffixes,
setup). -/
theorem secPartition_preserves_run₂ (m₀ : Finset S × M) (A : Finset Z)
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffSector (Finset S × M) A i)
    {B C : QReg} {β : Type} (x : QComp (recHwSpec X Z S M) B C β)
    (hx : IFreeM.IsChargeBound x (portCharge κ) 0) :
    (secPartition (Finset S × M) A).preserves (A := B) (B := C)
      ((runtimeR m₀).run₂ .instruments x) :=
  fun i ρ a ↦ preserves_run₂_ecut m₀ κ hκ (partSet _ A i) (onA_partEvent A i) (fun _ ↦ Iff.rfl)
    x hx a ρ

/-- **The partition preserves calls of `runtimeR` off `A`** (direct sponge calls). -/
theorem secPartition_preserves_queryStep (m₀ : Finset S × M) (A : Finset Z)
    {i : (recHwSpec X Z S M).Port} (hi : OffSector (Finset S × M) A i) {B : QReg} (E : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E) :
    (secPartition (Finset S × M) A).preserves (A := B) (B := QReg.of ((recHwSpec X Z S M).Out i × E))
      ((runtimeR m₀).queryStep i E ℓ) :=
  fun j ρ r ↦ runtimeR_post_ecut m₀ (partSet _ A j) (onA_partEvent A j) (fun _ ↦ Iff.rfl) hi E ℓ
    r ρ

variable {D : S → Type} {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good)) {B C : QReg} {α β : Type}
  (suffix : α → QComp (recHwSpec X Z S M) B C β)

theorem compat_sign (m₀ : Finset S × M) (A : Finset Z)
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffSector (Finset S × M) A i)
    (hsign : ∀ {A' : QReg} (m : Req) (E : QReg) (e : A' ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    {A' : QReg} (m : Req) (E : QReg) (e : A' ≃ U × E) (w : Word) :
    (secPartition (Finset S × M) A).preserves (A := A') (B := QReg.of (U × E))
      (Cut.request (runtimeR m₀) v sg m E e w) :=
  secPartition_preserves_run₂ m₀ A κ hκ _ (hsign m E e w)

theorem compat_clear (m₀ : Finset S × M) (A : Finset Z)
    (G : ∀ A' : QReg, Req → Word → Set (A' × (runtimeR (X := X) (Z := Z) m₀).D))
    (hG : ∀ (A' : QReg) m w, SecInvariant A (G A' m w)) {A' : QReg} (m : Req) (w : Word)
    (i : Option (↥A → X)) (ρ : SubState (A' × (runtimeR (X := X) (Z := Z) m₀).D)) :
    Cut.retain (G A' m w) ((secPartition (Finset S × M) A).cut i ρ) =
      (secPartition (Finset S × M) A).cut i (Cut.retain (G A' m w) ρ) :=
  retain_ecut _ (onA_partEvent A i) (fun _ ↦ Iff.rfl) (hG _ m w) ρ

theorem compat_prim (A : Finset Z) {A' : QReg} (o : LocalSig.instruments.{0}.Op A')
    (i : Option (↥A → X)) (ρ : SubState (A' × QReg.of (HwReg X Z (Finset S × M))))
    (b : LocalSig.instruments.Outcome o) :
    ((LocalSig.Interp.instruments o).frame (QReg.of (HwReg X Z (Finset S × M)))).post
        ((secPartition (Finset S × M) A).cut i ρ) b =
      (secPartition (Finset S × M) A).cut (A := LocalSig.instruments.next o b) i
        (((LocalSig.Interp.instruments o).frame (QReg.of (HwReg X Z (Finset S × M)))).post ρ b) :=
  SubState.ext (frame_branch_conj LocalSig.Interp.instruments o
    (D := QReg.of (HwReg X Z (Finset S × M))) (hwDecProj (partSet (Finset S × M) A i)) b
    ρ.matrix)

/-- **The sector partition is compatible with the pruned game.** Signing requests and final
suffixes of zero charge, for a charge `κ` vanishing only off `A`, and clear projections of sets
invariant off `A`. -/
theorem compatible (m₀ : Finset S × M) (A : Finset Z)
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffSector (Finset S × M) A i)
    (G : ∀ A' : QReg, Req → Word → Set (A' × (runtimeR (X := X) (Z := Z) m₀).D))
    (hsign : ∀ {A' : QReg} (m : Req) (E : QReg) (e : A' ≃ U × E) (w : Word),
      IFreeM.IsChargeBound (realizeT v (framed (sg w) m E e)) (portCharge κ) 0)
    (hfinal : ∀ a, IFreeM.IsChargeBound (suffix a) (portCharge κ) 0)
    (hG : ∀ (A' : QReg) m w, SecInvariant A (G A' m w)) :
    Cut.Compatible ports (runtimeR m₀) v sg suffix G (secPartition (Finset S × M) A) where
  prim o i ρ b := compat_prim A o i ρ b
  direct i E e :=
    secPartition_preserves_queryStep m₀ A (i := .inl (.inl (.inl (ports i)))) trivial E e
  sign m E e w := compat_sign v sg m₀ A κ hκ hsign m E e w
  clear m w i ρ := compat_clear m₀ A G hG m w i ρ
  final a := secPartition_preserves_run₂ m₀ A κ hκ _ (hfinal a)

end compat

end leanSphincs.QuantumGame.StaticWave.Sector

end
