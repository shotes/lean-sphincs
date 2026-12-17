module

public import Proof.Quantum.Sponge.Oracle.Hardwired.Classical
public import Proof.Quantum.Sponge.Oracle.Hardwired.Event

@[expose] public section

/-!
# No empty decompressed cell along the runs of the hardwired runtime

* **A runtime in a conjugated basis** (`conjReg`, `run_conjReg`): conjugating every branch by a
  Hermitian involution `C` of the private register simulates the conjugated runs.
* **Support invariants** (`supportedOn_queryStep_of_step`, `supportedOn_run_of_steps`,
  `forallQueries_supportedOn_of_steps`): if every step keeps the private register supported on
  `P`, so does every branch of every run, and so does the operator presented to every call.
* **The ports in the decompressed basis** (`compressAll_mul_cellRead_mul_compressAll`,
  `compressAll_mul_cellDiscard_mul_compressAll_ne_zero`): a read is classical, a program call
  leaves its cell holding a value.
* **No empty decompressed cell** (`noBot_run_spongeHardwiredRuntime`,
  `noBot_run_spongeHardwiredRuntime_extend`): in the basis where every database cell is
  decompressed, every branch of every run of the hardwired runtime from any hardwired start
  `(∅, W₀, m₀)`, and of its extension by ports keeping `NoBot` in that basis (`StepsKeepNoBot`,
  e.g. classical moves of the hardwired cells and memory, `stepsKeepNoBot_of_clsKraus`), is
  supported on registers whose databases have no empty cell.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Quantum.Sponge

open Quantum

universe u v w u₁ v₁

section conjReg

variable {spec : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime spec) (C : Matrix R.D R.D ℂ)
  (hC : C * C = 1) (hCh : Cᴴ = C)

include hC hCh in
theorem trace_conj_one_kronecker {E : Type} [Fintype E] [DecidableEq E]
    (ρ : Matrix (E × R.D) (E × R.D) ℂ) :
    (MatrixMap.conj ((1 : Matrix E E ℂ) ⊗ₖ C) ρ).trace = ρ.trace := by
  rw [MatrixMap.trace_conj_apply, conjTranspose_kronecker, conjTranspose_one, hCh,
    ← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one, Matrix.one_mul]

include hC in
theorem conj_one_kronecker_comp_self {E : Type} [Fintype E] [DecidableEq E] :
    MatrixMap.conj ((1 : Matrix E E ℂ) ⊗ₖ C) ∘ₗ MatrixMap.conj ((1 : Matrix E E ℂ) ⊗ₖ C) =
      LinearMap.id := by
  rw [← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, hC, one_kronecker_one,
    MatrixMap.conj_one]

/-- **The runtime in the basis conjugated by `C`**: every branch conjugated by `id ⊗ C` on both
sides (`C` a Hermitian involution). -/
@[reducible]
noncomputable def conjReg : QuantumRuntime spec where
  D := R.D
  init := R.init
  step i := SubInstrument.ofIsTNISum
    (fun r ↦ MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ C) ∘ₗ
      (R.step i).branch r ∘ₗ MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ C))
    (fun r ↦ ((MatrixMap.isCP_conj _).comp ((R.step i).isCP_branch r)).comp
      (MatrixMap.isCP_conj _))
    fun s ρ hρ ↦ by
      have hρ' := (MatrixMap.isCP_conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ C)).posSemidef hρ
      have h := (R.step i).isTNI_sum s _ hρ'
      have e : (∑ a ∈ s, MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ C) ∘ₗ
          (R.step i).branch a ∘ₗ MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ C)) ρ =
          MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ C)
            ((∑ a ∈ s, (R.step i).branch a)
              (MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ C) ρ)) := by
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
      rw [e, trace_conj_one_kronecker R C hC hCh]
      exact h.trans_eq (by rw [trace_conj_one_kronecker R C hC hCh])

theorem conjReg_branch (i : spec.Port) (r : spec.Result i) :
    ((conjReg R C hC hCh).step i).branch r =
      MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ C) ∘ₗ (R.step i).branch r ∘ₗ
        MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ C) :=
  rfl

/-- **Simulation in the conjugated basis**: running in `conjReg` from the conjugated operator is
the conjugated run. -/
theorem run_conjReg {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) (p : Σ u, W u) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    ((conjReg R C hC hCh).run I x).branch p
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ) =
      MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ C) ((R.run I x).branch p ρ) := by
  have h := QuantumRuntime.simulation I (R₁ := R) (R₂ := conjReg R C hC hCh)
    (V := MatrixMap.conj C) (fun i r ↦ by
      rw [MatrixMap.amplifyLeft_conj, MatrixMap.amplifyLeft_conj, conjReg_branch R C hC hCh,
        LinearMap.comp_assoc, LinearMap.comp_assoc, conj_one_kronecker_comp_self R C hC,
        LinearMap.comp_id]) x p
  have h' := LinearMap.congr_fun h ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj] at h'
  exact h'

end conjReg

/-! ## Support invariants along a run -/

section supp

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-- **The operator presented to a call keeps a support condition** of the runtime register. -/
theorem supportedOn_callInput {Y : Type*} (g : R.D → Y) (S : Set Y) {A : QReg} (i : spec.Port)
    (E : QReg) (ℓ : A ≃ spec.In i × E) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : QuerySupportedOn (fun m : A × R.D ↦ g m.2) S ρ) :
    QuerySupportedOn (fun m : (spec.In i × R.D) × E ↦ g m.1.2) S
      ((SubInstrument.relabel (QuantumRuntime.queryEquivIn ℓ R.D)).branch () ρ) :=
  (h.branch_relabel (QuantumRuntime.queryEquivIn ℓ R.D)).imp fun m hm ↦ by
    obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivIn ℓ R.D).surjective m
    rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

/-- **One call moves a support condition of the runtime register** as its step does. -/
theorem supportedOn_queryStep_of_step {Y : Type*} (g : R.D → Y) (S S' : Set Y) {A : QReg}
    (i : spec.Port)
    (hR : ∀ r (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ g m.2) S σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ g m.2) S' ((R.step i).branch r σ))
    (E : QReg) (ℓ : A ≃ spec.In i × E) (r : spec.Result i)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (h : QuerySupportedOn (fun m : A × R.D ↦ g m.2) S ρ) :
    QuerySupportedOn (fun m : (spec.Out i × E) × R.D ↦ g m.2) S'
      ((R.queryStep i E ℓ).branch r ρ) := by
  rw [QuantumRuntime.queryStep_branch_apply, DSubInstrument.branch_frame_apply]
  have h₂ := QuerySupportedOn.amplify_fst (q := fun m : spec.In i × R.D ↦ g m.2)
    (q' := fun m : spec.Out i × R.D ↦ g m.2) (fun σ hσ ↦ hR r σ hσ)
    (supportedOn_callInput R g S i E ℓ h)
  refine (h₂.branch_relabel (QuantumRuntime.queryEquivOut _ R.D E)).imp fun m hm ↦ ?_
  obtain ⟨y, rfl⟩ := (QuantumRuntime.queryEquivOut _ R.D E).surjective m
  rwa [Function.comp_apply, Equiv.symm_apply_apply] at hm

variable (P : Set R.D)

/-- **A support invariant of the runtime register along a run**: if every step keeps the support
in `P`, every branch of every run does. -/
theorem supportedOn_run_of_steps
    (hR : ∀ i r (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ m.2) P σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ m.2) P ((R.step i).branch r σ))
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) P ρ) (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × R.D ↦ m.2) P ((R.run I x).branch p ρ) := by
  classical
  induction x using QuantumComp.inductionOn with
  | pure _ y =>
    rw [QuantumRuntime.run_pure]
    by_cases hp : p = ⟨_, y⟩
    · subst hp
      rw [DSubInstrument.branch_ret_self]
      exact hρ
    · rw [DSubInstrument.branch_ret_of_ne _ hp]
      exact querySupportedOn_zero _ _
  | primBind _ o k ih =>
    rw [QuantumRuntime.run_primBind, DSubInstrument.branch_bind_apply]
    exact QuerySupportedOn.tsum fun c ↦ ih c (QuerySupportedOn.amplify_snd (q := id) hρ _)
  | queryBind _ i E ℓ k ih =>
    rw [QuantumRuntime.run_queryBind, DSubInstrument.branch_bind_apply]
    exact QuerySupportedOn.tsum fun r ↦
      ih r (supportedOn_queryStep_of_step R id P P i (hR i) E ℓ r hρ)

/-- **A support invariant at every call**: if every step keeps the support in `P`, every call of
every run is presented an operator supported in `P`. -/
theorem forallQueries_supportedOn_of_steps
    (hR : ∀ i r (σ : Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ),
      QuerySupportedOn (fun m : spec.In i × R.D ↦ m.2) P σ →
        QuerySupportedOn (fun m : spec.Out i × R.D ↦ m.2) P ((R.step i).branch r σ))
    {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w} {A : QReg}
    (x : QuantumComp L spec W A) {ρ : Matrix (A × R.D) (A × R.D) ℂ}
    (hρ : QuerySupportedOn (fun m : A × R.D ↦ m.2) P ρ) :
    R.ForallQueries I (fun i E σ ↦
      QuerySupportedOn (fun m : (spec.In i × R.D) × E ↦ m.1.2) P σ) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind _ o k ih =>
    exact fun b ↦ ih b (QuerySupportedOn.amplify_snd (q := id) hρ _)
  | queryBind _ i E ℓ k ih =>
    exact ⟨supportedOn_callInput R id P i E ℓ hρ,
      fun r ↦ ih r (supportedOn_queryStep_of_step R id P P i (hR i) E ℓ r hρ)⟩

end supp


/-! ## The ports of the hardwired runtime in the decompressed basis -/

section cell

variable {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]

omit [DecidableEq A] [DecidableEq Y] in
theorem kron_one_mul_clsKraus {T B : Type} [Fintype T] [Fintype B] [DecidableEq B]
    (V : Matrix T T ℂ) (p : B → Prop) [DecidablePred p] (φ : B → B) (R : B → Matrix T T ℂ) :
    (V ⊗ₖ (1 : Matrix B B ℂ)) * clsKraus p φ R = clsKraus p φ fun b ↦ V * R b := by
  ext ⟨s', b'⟩ ⟨s, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, clsKraus_apply]
  have key : ∀ t, ∑ c, V s' t * (if b' = c then (1 : ℂ) else 0) *
      (if p b ∧ c = φ b then R b t s else 0) = if p b ∧ b' = φ b then V s' t * R b t s else 0 := by
    intro t
    rw [Finset.sum_eq_single b' (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun t _ ↦ key t]
  split_ifs <;> simp [Matrix.mul_apply]

omit [DecidableEq A] [DecidableEq Y] in
theorem clsKraus_mul_kron_one {T B : Type} [Fintype T] [Fintype B] [DecidableEq B]
    (V : Matrix T T ℂ) (p : B → Prop) [DecidablePred p] (φ : B → B) (R : B → Matrix T T ℂ) :
    clsKraus p φ R * (V ⊗ₖ (1 : Matrix B B ℂ)) = clsKraus p φ fun b ↦ R b * V := by
  ext ⟨s', b'⟩ ⟨s, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, clsKraus_apply]
  have key : ∀ t, ∑ c, (if p c ∧ b' = φ c then R c s' t else 0) * (V t s *
      (if c = b then (1 : ℂ) else 0)) = if p b ∧ b' = φ b then R b s' t * V t s else 0 := by
    intro t
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp)]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun t _ ↦ key t]
  split_ifs <;> simp [Matrix.mul_apply]

omit [DecidableEq A] [DecidableEq Y] in
/-- Conjugating a classical Kraus operator by an operator on its quantum factor. -/
theorem kron_one_mul_clsKraus_mul_kron_one {T B : Type} [Fintype T] [Fintype B] [DecidableEq B]
    (V : Matrix T T ℂ) (p : B → Prop) [DecidablePred p] (φ : B → B) (R : B → Matrix T T ℂ) :
    (V ⊗ₖ (1 : Matrix B B ℂ)) * clsKraus p φ R * (V ⊗ₖ (1 : Matrix B B ℂ)) =
      clsKraus p φ fun b ↦ V * R b * V := by
  rw [kron_one_mul_clsKraus, clsKraus_mul_kron_one]

omit [Fintype Y] in
/-- The compressed cell-`a` discard as a pi-tensor product: `|⊥⟩⟨o|` at `a`. -/
theorem cellDiscard_eq_piKron (a : A) (o : Option Y) :
    cellDiscard (Y := Y) a o =
      piKron (Function.update (fun _ ↦ (1 : Matrix (Option Y) (Option Y) ℂ)) a
        (Matrix.of fun u u' ↦ if u = none ∧ u' = o then 1 else 0)) := by
  ext D' D
  rw [piKron_apply, Fintype.prod_eq_mul_prod_compl a, Function.update_self]
  have hrest : ∏ x ∈ ({a}ᶜ : Finset A), Function.update
      (fun _ ↦ (1 : Matrix (Option Y) (Option Y) ℂ)) a
        (Matrix.of fun u u' ↦ if u = none ∧ u' = o then 1 else 0) x (D' x) (D x) =
      if ∀ x ∈ ({a}ᶜ : Finset A), D' x = D x then 1 else 0 := by
    by_cases h : ∀ x ∈ ({a}ᶜ : Finset A), D' x = D x
    · simp only [eq_true h, ↓reduceIte]
      refine Finset.prod_eq_one fun x hx ↦ ?_
      rw [Function.update_of_ne (by simpa using hx), h x hx, Matrix.one_apply_eq]
    · simp only [eq_false h, ↓reduceIte]
      simp only [not_forall] at h
      obtain ⟨x, hx, hne⟩ := h
      exact Finset.prod_eq_zero hx (by
        rw [Function.update_of_ne (by simpa using hx), Matrix.one_apply_ne hne])
  rw [hrest, cellDiscard, of_apply, of_apply]
  by_cases h : D a = o ∧ D' = Function.update D a none
  · obtain ⟨h1, rfl⟩ := h
    simp [h1]
    exact fun x hx ↦ Function.update_of_ne hx _ _
  · simp only [h, ↓reduceIte]
    by_cases h1 : D' a = none ∧ D a = o
    · have h2 : ¬ ∀ x ∈ ({a}ᶜ : Finset A), D' x = D x := fun h2 ↦ h ⟨h1.2, funext fun x ↦ by
        by_cases hx : x = a
        · subst hx
          rw [Function.update_self, h1.1]
        · rw [Function.update_of_ne hx, h2 x (by simpa using hx)]⟩
      simp only [eq_false h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

variable [Nonempty Y]

/-- **A read in the decompressed basis is classical**: the projector on the databases whose cell
`a`, overwritten by the hardwired value, is `o`. -/
theorem compressAll_mul_cellRead_mul_compressAll (w : Database A Y) (a : A) (o : Option Y) :
    compressAll A Y * cellRead w a o * compressAll A Y =
      diagonal fun D : Database A Y ↦ if (w a).or (D a) = o then (1 : ℂ) else 0 := by
  rcases hw : w a with _ | v
  · have hr : cellRead w a o = compressAll A Y *
        (diagonal fun D : Database A Y ↦ if D a = o then (1 : ℂ) else 0) * compressAll A Y := by
      rw [← compressAt_mul_diagonal_cell_mul_compressAt]
      simp [cellRead, hw]
    rw [hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compressAll_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, compressAll_mul_self, Matrix.mul_one]
    congr 1
  · have hr : cellRead w a o = if o = some v then 1 else 0 := by simp [cellRead, hw]
    rw [hr]
    by_cases ho : o = some v
    · subst ho
      simp [compressAll_mul_self]
    · have ho' : ¬ some v = o := fun h ↦ ho h.symm
      simp [ho, ho']

/-- **A discard in the decompressed basis**: it keeps every other cell and leaves cell `a`
holding a value (the uniform superposition of the values). -/
theorem compressAll_mul_cellDiscard_mul_compressAll_ne_zero {a : A} {o : Option Y}
    {D' D : Database A Y}
    (h : (compressAll A Y * cellDiscard a o * compressAll A Y) D' D ≠ 0) :
    (∀ b, b ≠ a → D' b = D b) ∧ (D' a).isSome := by
  rw [cellDiscard_eq_piKron, compressAll, piKron_mul, piKron_mul, piKron_apply] at h
  have hf := Finset.prod_ne_zero_iff.mp h
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · have hb' := hf b (Finset.mem_univ b)
    rw [Function.update_of_ne hb, Matrix.mul_one, cellCompress_mul_self] at hb'
    by_contra hne
    exact hb' (Matrix.one_apply_ne hne)
  · have ha := hf a (Finset.mem_univ a)
    rw [Function.update_self] at ha
    simp only [Matrix.mul_apply, of_apply, mul_ite, mul_one, mul_zero] at ha
    rcases hD : D' a with _ | y
    · rw [hD] at ha
      simp at ha
    · rfl

end cell

/-! ## No empty decompressed cell in runtime 2 with record ports -/

section noBot


variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Every cell of the three databases holds a value. -/
def NoBotDb (D : DbReg X Z) : Prop :=
  (∀ z, (D.1 z).isSome) ∧ (∀ x, (D.2.1 x).isSome) ∧ ∀ x, (D.2.2 x).isSome

/-- An operator on one database whose nonzero entries lead from databases with no empty cell to
databases with no empty cell. -/
def CellKeeps {A Y : Type} (N : Matrix (Database A Y) (Database A Y) ℂ) : Prop :=
  ∀ D' D, N D' D ≠ 0 → (∀ a, (D a).isSome) → ∀ a, (D' a).isSome

/-- An operator on the three databases whose nonzero entries keep `NoBotDb`. -/
def KeepsNoBot (N : Matrix (DbReg X Z) (DbReg X Z) ℂ) : Prop :=
  ∀ D' D, N D' D ≠ 0 → NoBotDb D → NoBotDb D'

theorem cellKeeps_diagonal {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (f : Database A Y → ℂ) : CellKeeps (diagonal f) := by
  intro D' D h hD
  by_cases he : D' = D
  · subst he
    exact hD
  · exact absurd (diagonal_apply_ne f he) h

theorem cellKeeps_one {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] :
    CellKeeps (1 : Matrix (Database A Y) (Database A Y) ℂ) := by
  rw [← diagonal_one]
  exact cellKeeps_diagonal _

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem keepsNoBot_kron {N₁ : Matrix (Database Z X) (Database Z X) ℂ}
    {N₂ N₃ : Matrix (Database X Z) (Database X Z) ℂ} (h₁ : CellKeeps N₁) (h₂ : CellKeeps N₂)
    (h₃ : CellKeeps N₃) : KeepsNoBot (N₁ ⊗ₖ (N₂ ⊗ₖ N₃)) := by
  intro D' D h hD
  rw [kroneckerMap_apply, kroneckerMap_apply] at h
  exact ⟨h₁ _ _ (left_ne_zero_of_mul h) hD.1, h₂ _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    hD.2.1, h₃ _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul h)) hD.2.2⟩

variable [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z]

omit [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z] in
theorem compressDbs_mul_kron_mul_compressDbs (N₁ : Matrix (Database Z X) (Database Z X) ℂ)
    (N₂ N₃ : Matrix (Database X Z) (Database X Z) ℂ) :
    compressDbs X Z * (N₁ ⊗ₖ (N₂ ⊗ₖ N₃)) * compressDbs X Z =
      (compressAll Z X * N₁ * compressAll Z X) ⊗ₖ ((compressAll X Z * N₂ * compressAll X Z) ⊗ₖ
        (compressAll X Z * N₃ * compressAll X Z)) := by
  simp only [compressDbs, ← mul_kronecker_mul]

theorem cellKeeps_compressAll_one {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] :
    CellKeeps (compressAll A Y * 1 * compressAll A Y) := by
  rw [Matrix.mul_one, compressAll_mul_self]
  exact cellKeeps_one (A := A) (Y := Y)

theorem cellKeeps_compressAll_cellRead {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (w : Database A Y) (a : A) (o : Option Y) :
    CellKeeps (compressAll A Y * cellRead w a o * compressAll A Y) := by
  rw [compressAll_mul_cellRead_mul_compressAll]
  exact cellKeeps_diagonal (A := A) (Y := Y) _

theorem cellKeeps_compressAll_cellDiscard {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (a : A) (o : Option Y) :
    CellKeeps (compressAll A Y * cellDiscard a o * compressAll A Y) := by
  intro D' D h hD b
  obtain ⟨h₁, h₂⟩ := compressAll_mul_cellDiscard_mul_compressAll_ne_zero h
  by_cases hb : b = a
  · subst hb
    exact h₂
  · rw [h₁ b hb]
    exact hD b

omit [Nonempty X] [Nonempty Z] in
theorem keepsNoBot_one : KeepsNoBot (compressDbs X Z * 1 * compressDbs X Z) := by
  rw [Matrix.mul_one, compressDbs_mul_self, ← one_kronecker_one, ← one_kronecker_one]
  exact keepsNoBot_kron (cellKeeps_one (A := Z) (Y := X)) (cellKeeps_one (A := X) (Y := Z))
    (cellKeeps_one (A := X) (Y := Z))

omit [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z] in
theorem keepsNoBot_of_cells {N₁ : Matrix (Database Z X) (Database Z X) ℂ}
    {N₂ N₃ : Matrix (Database X Z) (Database X Z) ℂ}
    (h₁ : CellKeeps (compressAll Z X * N₁ * compressAll Z X))
    (h₂ : CellKeeps (compressAll X Z * N₂ * compressAll X Z))
    (h₃ : CellKeeps (compressAll X Z * N₃ * compressAll X Z)) :
    KeepsNoBot (compressDbs X Z * (N₁ ⊗ₖ (N₂ ⊗ₖ N₃)) * compressDbs X Z) := by
  rw [compressDbs_mul_kron_mul_compressDbs]
  exact keepsNoBot_kron h₁ h₂ h₃

variable {M' : Type} [Fintype M'] [DecidableEq M']

/-- The databases of a register have no empty cell. -/
def NoBot (s : HwReg X Z M') : Prop :=
  NoBotDb s.1

omit [Nonempty X] [Nonempty Z] [AddCommGroup X] [AddCommGroup Z] in
/-- A classical Kraus operator of the hardwired register, in the decompressed basis, keeps
`NoBot` when its database operators do. -/
theorem noBot_of_clsKraus (p : Hw X Z × M' → Prop) {_ : DecidablePred p}
    (φ : Hw X Z × M' → Hw X Z × M')
    (R : Hw X Z × M' → Matrix (DbReg X Z) (DbReg X Z) ℂ)
    (hR : ∀ b, KeepsNoBot (compressDbs X Z * R b * compressDbs X Z)) (m' m : Unit × HwReg X Z M')
    (h : (((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M') *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ clsKraus p φ R) *
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ compressReg X Z M')) m' m ≠ 0) (hm : NoBot m.2) :
    NoBot m'.2 := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, compressReg,
    kron_one_mul_clsKraus_mul_kron_one] at h
  have h' := (one_kronecker_ne_zero (a := m.1) (a' := m'.1) (b := m.2) (b' := m'.2) h).2
  rw [clsKraus_apply] at h'
  split_ifs at h' with hc
  · exact hR _ _ _ h' hm
  · exact absurd rfl h'

omit [Nonempty X] [Nonempty Z] in
theorem one_kron_mul_hwPort_mul_one_kron {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (read : HwReg X Z M' → A → Y) :
    ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M') * hwPort read *
        ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M') = tableOracle read := by
  have hCC : ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M') *
      ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, compressReg_mul_self, one_kronecker_one]
  rw [hwPort, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul, Matrix.mul_assoc,
    hCC, Matrix.mul_one]

omit [Nonempty X] [Nonempty Z] [Fintype M'] [AddCommGroup X] [AddCommGroup Z] in
theorem noBot_of_tableOracle {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (read : HwReg X Z M' → A → Y)
    (m' m : (A × Y) × HwReg X Z M') (h : tableOracle read m' m ≠ 0) (hm : NoBot m.2) :
    NoBot m'.2 := by
  rw [tableOracle_apply] at h
  split_ifs at h with he
  · rw [he]
    exact hm
  · exact absurd rfl h

omit [Nonempty X] [Nonempty Z] in
theorem noBot_of_hwPort {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y]
    [DecidableEq Y] [AddCommGroup Y] (read : HwReg X Z M' → A → Y)
    (m' m : (A × Y) × HwReg X Z M')
    (h : (((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M') * hwPort read *
      ((1 : Matrix (A × Y) (A × Y) ℂ) ⊗ₖ compressReg X Z M')) m' m ≠ 0) (hm : NoBot m.2) :
    NoBot m'.2 := by
  rw [one_kron_mul_hwPort_mul_one_kron] at h
  exact noBot_of_tableOracle read m' m h hm

/-- A branch conjugated on both sides by the decompression of the register. -/
theorem conj_one_kron_conj_apply {I O : Type} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O]
    (K : Matrix (O × HwReg X Z M') (I × HwReg X Z M') ℂ)
    (σ : Matrix (I × HwReg X Z M') (I × HwReg X Z M') ℂ) :
    MatrixMap.conj ((1 : Matrix O O ℂ) ⊗ₖ compressReg X Z M')
        (MatrixMap.conj K (MatrixMap.conj ((1 : Matrix I I ℂ) ⊗ₖ compressReg X Z M') σ)) =
      MatrixMap.conj (((1 : Matrix O O ℂ) ⊗ₖ compressReg X Z M') * K *
        ((1 : Matrix I I ℂ) ⊗ₖ compressReg X Z M')) σ := by
  rw [MatrixMap.conj_mul, MatrixMap.conj_mul]
  rfl

/-- **Steps keeping `NoBot` in the decompressed basis**: every branch, conjugated by the
decompression of every database cell, maps operators supported on registers with no empty cell to
such operators. -/
def StepsKeepNoBot {spec : QuantumOracleSpec.{0, 0}}
    (step : ∀ i, SubInstrument (spec.In i × QReg.of (HwReg X Z M'))
      (spec.Out i × QReg.of (HwReg X Z M')) (spec.Result i)) : Prop :=
  ∀ i r (σ : Matrix (spec.In i × HwReg X Z M') (spec.In i × HwReg X Z M') ℂ),
    QuerySupportedOn (fun m : spec.In i × HwReg X Z M' ↦ m.2) {s | NoBot s} σ →
      QuerySupportedOn (fun m : spec.Out i × HwReg X Z M' ↦ m.2) {s | NoBot s}
        (MatrixMap.conj ((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ compressReg X Z M')
          ((step i).branch r
            (MatrixMap.conj ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ compressReg X Z M') σ)))

/-- **Kraus steps keep `NoBot`** when their decompressed Kraus operators do, entry by entry. -/
theorem stepsKeepNoBot_of_kraus {spec : QuantumOracleSpec.{0, 0}}
    (step : ∀ i, SubInstrument (spec.In i × QReg.of (HwReg X Z M'))
      (spec.Out i × QReg.of (HwReg X Z M')) (spec.Result i))
    (K : ∀ i, spec.Result i → Matrix (spec.Out i × HwReg X Z M') (spec.In i × HwReg X Z M') ℂ)
    (hK : ∀ i r, (step i).branch r = MatrixMap.conj (K i r))
    (hcls : ∀ i r (m' : spec.Out i × HwReg X Z M') (m : spec.In i × HwReg X Z M'),
      (((1 : Matrix (spec.Out i) (spec.Out i) ℂ) ⊗ₖ compressReg X Z M') * K i r *
        ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ compressReg X Z M')) m' m ≠ 0 →
        NoBot m.2 → NoBot m'.2) :
    StepsKeepNoBot step := by
  intro i r σ hσ
  rw [hK, conj_one_kron_conj_apply]
  exact QuerySupportedOn.conj hσ fun m' m h hm ↦ hcls i r m' m h hm

variable (X Z) in
/-- The Kraus operators of the hardwired runtime. -/
noncomputable def hwRuntimeKraus (W₀ : Hw X Z) (m₀ : M') : ∀ i : (hwSpec X Z M').Port,
    (hwSpec X Z M').Result i →
      Matrix ((hwSpec X Z M').Out i × HwReg X Z M') ((hwSpec X Z M').In i × HwReg X Z M') ℂ
  | .inl (.inl i), _ => (spongeHardwired X Z W₀ m₀).U i
  | .inl (.inr c), r => hwReadKraus c r
  | .inr c, r => hwProgKraus c r

/-- **Every step of the hardwired runtime keeps `NoBot` in the decompressed basis.** The sponge
ports and the reads keep the decompressed databases; a program call resets its cell to the
compressed `⊥`, the uniform superposition of the values. -/
theorem stepsKeepNoBot_spongeHardwiredRuntime (W₀ : Hw X Z) (m₀ : M') :
    StepsKeepNoBot (spongeHardwiredRuntime X Z W₀ m₀).step := by
  refine stepsKeepNoBot_of_kraus _ (hwRuntimeKraus X Z W₀ m₀) (fun i r ↦ ?_) fun i r m' m hK hm ↦ ?_
  · rcases i with (i | c) | c
    · exact spongeHardwiredRuntime_step_sponge W₀ m₀ i r
    · exact spongeHardwiredRuntime_step_read W₀ m₀ c r
    · exact spongeHardwiredRuntime_step_prog W₀ m₀ c r
  rcases i with (i | c) | c
  · cases i <;> exact noBot_of_hwPort _ m' m hK hm
  · cases c with
    | readH z upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      rw [← one_kronecker_one]
      exact keepsNoBot_of_cells (cellKeeps_compressAll_cellRead _ _ _) cellKeeps_compressAll_one
        cellKeeps_compressAll_one
    | readK x upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one (cellKeeps_compressAll_cellRead _ _ _)
        cellKeeps_compressAll_one
    | readK' x upd =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one cellKeeps_compressAll_one
        (cellKeeps_compressAll_cellRead _ _ _)
  · cases c with
    | programH z v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      rw [← one_kronecker_one]
      exact keepsNoBot_of_cells (cellKeeps_compressAll_cellDiscard _ _) cellKeeps_compressAll_one
        cellKeeps_compressAll_one
    | programK x v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one (cellKeeps_compressAll_cellDiscard _ _)
        cellKeeps_compressAll_one
    | programK' x v =>
      refine noBot_of_clsKraus _ _ _ (fun b ↦ ?_) m' m hK hm
      exact keepsNoBot_of_cells cellKeeps_compressAll_one cellKeeps_compressAll_one
        (cellKeeps_compressAll_cellDiscard _ _)

/-- **Extending the hardwired runtime by ports keeping `NoBot`** keeps every step keeping it. -/
theorem stepsKeepNoBot_extend (W₀ : Hw X Z) (m₀ : M') {t : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (t.In j × QReg.of (HwReg X Z M'))
      (t.Out j × QReg.of (HwReg X Z M')) (t.Result j))
    (h' : StepsKeepNoBot step') :
    StepsKeepNoBot ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := t) step').step := by
  rintro (i | j) r σ hσ
  · exact stepsKeepNoBot_spongeHardwiredRuntime W₀ m₀ i r σ hσ
  · exact h' j r σ hσ

/-- A runtime on the hardwired register started at `(∅, W₀, m₀)`, by its steps. -/
@[reducible]
noncomputable def hwRuntimeOf {spec : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M')
    (step : ∀ i, SubInstrument (spec.In i × QReg.of (HwReg X Z M'))
      (spec.Out i × QReg.of (HwReg X Z M')) (spec.Result i)) : QuantumRuntime spec where
  D := QReg.of (HwReg X Z M')
  init := SubState.basis ((Database.empty, Database.empty, Database.empty), W₀, m₀)
  step := step

omit [Nonempty X] [Nonempty Z] in
/-- The initial operator of a hardwired runtime, in the decompressed basis, has no empty cell. -/
theorem noBot_init (W₀ : Hw X Z) (m₀ : M') {A : Type} [Fintype A] [DecidableEq A]
    (ρ : Matrix A A ℂ) :
    QuerySupportedOn (fun m : A × HwReg X Z M' ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ compressReg X Z M')
        (ρ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty), W₀, m₀) :
          HwReg X Z M')).matrix)) := by
  have h0 : QuerySupportedOn (fun m : A × HwReg X Z M' ↦ m.2)
      {((Database.empty, Database.empty, Database.empty), W₀, m₀)}
      (ρ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty), W₀, m₀) :
        HwReg X Z M')).matrix) := by
    intro m m' hm
    rw [SubState.matrix_basis, kroneckerMap_apply] at hm
    have h := right_ne_zero_of_mul hm
    rw [Matrix.single_apply] at h
    split_ifs at h with he
    · exact ⟨he.1.symm, he.2.symm⟩
    · exact absurd rfl h
  refine QuerySupportedOn.conj h0 fun m' m hK hm ↦ ?_
  have hK' := (one_kronecker_ne_zero (a := m.1) (a' := m'.1) (b := m.2) (b' := m'.2) hK).2
  rw [Set.mem_singleton_iff] at hm
  rw [hm, compressReg, kroneckerMap_apply, compressDbs, kroneckerMap_apply,
    kroneckerMap_apply] at hK'
  have hall : ∀ {A Y : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
      (D : Database A Y), compressAll A Y D Database.empty ≠ 0 → ∀ a, (D a).isSome := by
    intro A Y _ _ _ _ D hD a
    rw [compressAll_apply_empty] at hD
    split_ifs at hD with h
    · exact Option.isSome_iff_ne_none.mpr (h a)
    · exact absurd rfl hD
  have h₁ := left_ne_zero_of_mul hK'
  exact ⟨hall _ (left_ne_zero_of_mul h₁), hall _ (left_ne_zero_of_mul (right_ne_zero_of_mul h₁)),
    hall _ (right_ne_zero_of_mul (right_ne_zero_of_mul h₁))⟩

/-- **No empty decompressed cell, for any steps keeping `NoBot`**: on every branch of every run
of `hwRuntimeOf W₀ m₀ step` from `ρ ⊗ init`, the state in the decompressed basis is supported on
registers whose databases have no empty cell. -/
theorem noBot_run_of_steps {spec : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M')
    (step : ∀ i, SubInstrument (spec.In i × QReg.of (HwReg X Z M'))
      (spec.Out i × QReg.of (HwReg X Z M')) (spec.Result i))
    (hstep : StepsKeepNoBot step) {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w}
    {A : QReg} (x : QuantumComp L spec W A) (ρ : Matrix A A ℂ) (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × HwReg X Z M' ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ compressReg X Z M')
        (((hwRuntimeOf W₀ m₀ step).run I x).branch p
          (ρ ⊗ₖ (hwRuntimeOf W₀ m₀ step).init.matrix))) := by
  have h := supportedOn_run_of_steps
    (conjReg (hwRuntimeOf W₀ m₀ step) (compressReg X Z M') compressReg_mul_self
      conjTranspose_compressReg) {s | NoBot s} (fun i r σ hσ ↦ hstep i r σ hσ) I x
    (noBot_init W₀ m₀ ρ) p
  rw [run_conjReg (hwRuntimeOf W₀ m₀ step) (compressReg X Z M') compressReg_mul_self
    conjTranspose_compressReg I x p] at h
  exact h

/-- **No empty decompressed cell along the hardwired runtime**: every branch of every run of
`spongeHardwiredRuntime X Z W₀ m₀` from `ρ ⊗ init` is, in the decompressed basis, supported on
registers whose databases have no empty cell. -/
theorem noBot_run_spongeHardwiredRuntime (W₀ : Hw X Z) (m₀ : M') {L : LocalSig.{u, v}}
    (I : L.Interp) {W : QReg → Type w} {A : QReg} (x : QuantumComp L (hwSpec X Z M') W A)
    (ρ : Matrix A A ℂ) (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × HwReg X Z M' ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ compressReg X Z M')
        (((spongeHardwiredRuntime X Z W₀ m₀).run I x).branch p
          (ρ ⊗ₖ (spongeHardwiredRuntime X Z W₀ m₀).init.matrix))) :=
  noBot_run_of_steps W₀ m₀ _ (stepsKeepNoBot_spongeHardwiredRuntime W₀ m₀) I x ρ p

/-- **No empty decompressed cell along an extension of the hardwired runtime** by ports keeping
`NoBot` in the decompressed basis (e.g. record ports, by `stepsKeepNoBot_of_kraus` and
`noBot_of_clsKraus`). -/
theorem noBot_run_spongeHardwiredRuntime_extend (W₀ : Hw X Z) (m₀ : M')
    {t : QuantumOracleSpec.{0, 0}}
    (step' : ∀ j, SubInstrument (t.In j × QReg.of (HwReg X Z M'))
      (t.Out j × QReg.of (HwReg X Z M')) (t.Result j))
    (h' : StepsKeepNoBot step') {L : LocalSig.{u, v}} (I : L.Interp) {W : QReg → Type w}
    {A : QReg} (x : QuantumComp L ((hwSpec X Z M').sum t) W A) (ρ : Matrix A A ℂ)
    (p : Σ u, W u) :
    QuerySupportedOn (fun m : p.1 × HwReg X Z M' ↦ m.2) {s | NoBot s}
      (MatrixMap.conj ((1 : Matrix p.1 p.1 ℂ) ⊗ₖ compressReg X Z M')
        ((((spongeHardwiredRuntime X Z W₀ m₀).extend (t := t) step').run I x).branch p
          (ρ ⊗ₖ ((spongeHardwiredRuntime X Z W₀ m₀).extend (t := t) step').init.matrix))) :=
  noBot_run_of_steps W₀ m₀ _ (stepsKeepNoBot_extend W₀ m₀ step' h') I x ρ p

end noBot

end Quantum.Sponge

end
