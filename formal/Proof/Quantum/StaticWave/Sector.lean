module

public import Proof.Quantum.StaticWave.SectorProj
public import Proof.Quantum.Hybrid.Grade.Template
public import Proof.Quantum.StaticWave.Project

@[expose] public section

/-!
# The sector commutes with the runs that do not program `A`

The ports of the hardwired runtime extended by ports commuting with the sector (runtime 2 with
record ports, `runtimeR`, in particular), other than a program of an `h` cell in `A`
(`OffSector`), commute with `conj (secProj M A h)`; more generally with the decompressed projector
of any event looking only at the `h` cells in `A` (`OnA`).

* **Steps and calls** (`extend_step_comm_hwDecProj`, `runtimeR_step_comm_secProj`,
  `queryStep_comm_of_step_comm`, `runtimeR_queryStep_conj_secProj`): the branchwise equation
  `(R.queryStep i E ℓ).branch r (conj (1 ⊗ Π) ρ) = conj (1 ⊗ Π) ((R.queryStep i E ℓ).branch r ρ)`.
* **Substates** (`ecut`, `cut`, `runtimeR_post_ecut`, `runtimeR_post_cut`, `retain_ecut`,
  `retain_cut`): a decompressed event (the sector) as a substate operation, pushed through calls
  off `A` and through the `retain` of a cut of a set invariant off `A`.
* **Runs** (`forallQueries_conj_fixed`, `forallQueries_secFixed_runtimeR`,
  `forallQueries_decFixed_runtimeR`): an operator fixed by
  the sector presents sector-fixed operators to every later call of a run with no program in `A`.
* **The initial mass** (`trace_conj_secProj_init`, `wt_cut_init`; for any event
  `trace_conj_hwDecProj_init`, `wt_ecut_init`): `|X|⁻¹ ^ #A` times the trace; the uniform
  probability over total tables for an event.
* **A read of `z ∈ A` is deterministic on the sector** (`queryStep_readH_conj_secProj_eq_zero`,
  `runtimeR_post_readH_cut_eq_zero`): from an operator whose cell `z` is not hardwired, a call of
  `readH z upd` on the sector has weight zero on every outcome other than `some (h z)`.
-/

open Matrix
open scoped Kronecker ENNReal ComplexOrder

universe u v w u₁ v₁

namespace leanSphincs.QuantumGame.StaticWave.Sector

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

/-! ## Events on the cells of `A`, and the ports off `A` -/

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- A program port **off `A`**: not a program of an `h` cell in `A`. -/
def ProgOff (A : Finset Z) : HwProg X Z → Prop
  | .programH z _ => z ∉ A
  | _ => True

variable (M : Type) in
/-- **The ports off `A`** of the hardwired runtime extended by `t`: every port but a program of an
`h` cell in `A`. -/
def OffSector {t : QuantumOracleSpec.{0, 0}} (A : Finset Z) : ((hwSpec X Z M).sum t).Port → Prop
  | .inl (.inr p) => ProgOff A p
  | _ => True

omit [Fintype X] [Fintype Z] in
/-- An event on the cells of `A` is determined off the single-cell data of a program off `A`. -/
theorem offHw_single_of_onA {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    {p : HwProg X Z} (hp : ProgOff A p) : OffHw p.single F := by
  intro D D' h₁ _ _
  refine hF D D' fun z hz ↦ h₁ z ?_
  cases p with
  | programH z' v =>
    have hne : z ≠ z' := fun e ↦ hp (e ▸ hz)
    simp [HwProg.single, hne]
  | programK x v => rfl
  | programK' x v => rfl

variable [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **Every port off `A` commutes with the decompressed projector of an event on the cells of
`A`**, in the hardwired runtime extended by ports commuting with it: sponge ports and reads keep
the decompressed databases, a program off `A` changes only its own cell. -/
theorem extend_step_comm_hwDecProj {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {A : Finset Z} {F : DbReg X Z → Prop}
    (hF : OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    (hstep : ∀ j r, (step j).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft (t.In j) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft (t.Out j) ∘ₗ (step j).branch r)
    (i : ((hwSpec X Z M).sum t).Port) (hi : OffSector M A i)
    (r : ((hwSpec X Z M).sum t).Result i) :
    (((spongeHardwiredRuntime X Z W₀ m₀).extend step).step i).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft (((hwSpec X Z M).sum t).In i) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft (((hwSpec X Z M).sum t).Out i) ∘ₗ
        (((spongeHardwiredRuntime X Z W₀ m₀).extend step).step i).branch r := by
  rcases i with ((i | p) | p) | j
  · cases i <;> exact branch_comm_of_commute
      (spongeHardwiredRuntime_step_sponge W₀ m₀ _ r) (hwPort_commute_hwDecProj E _)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_read W₀ m₀ p r)
      (hwReadKraus_commute_hwDecProj E F hE p r)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_prog W₀ m₀ p r)
      (hwProgKraus_commute_hwDecProj E (offHw_single_of_onA hF hi) hE p.cellIn_single r)
  · exact hstep j r

/-- The sector version of `extend_step_comm_hwDecProj`. -/
theorem extend_step_comm_secProj {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (A : Finset Z) (h : Z → X)
    (hstep : ∀ j r, (step j).branch r ∘ₗ
        (MatrixMap.conj (secProj M A h)).amplifyLeft (t.In j) =
      (MatrixMap.conj (secProj M A h)).amplifyLeft (t.Out j) ∘ₗ (step j).branch r)
    (i : ((hwSpec X Z M).sum t).Port) (hi : OffSector M A i)
    (r : ((hwSpec X Z M).sum t).Result i) :
    (((spongeHardwiredRuntime X Z W₀ m₀).extend step).step i).branch r ∘ₗ
        (MatrixMap.conj (secProj M A h)).amplifyLeft (((hwSpec X Z M).sum t).In i) =
      (MatrixMap.conj (secProj M A h)).amplifyLeft (((hwSpec X Z M).sum t).Out i) ∘ₗ
        (((spongeHardwiredRuntime X Z W₀ m₀).extend step).step i).branch r :=
  extend_step_comm_hwDecProj W₀ m₀ step (secSet M A h) (onA_secEvent A h) (fun _ ↦ Iff.rfl)
    hstep i hi r

end ports

/-! ## Runtime 2 with record ports -/

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S]
  {M : Type} [Fintype M] [DecidableEq M]

/-- **A record port commutes with the decompressed projector of every database event.** -/
theorem recStep_comm_hwDecProj (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)]
    (F : DbReg X Z → Prop) (hE : ∀ s, s ∈ E ↔ F s.1) (T : Finset S) (r : Finset S × M) :
    (recStep (X := X) (Z := Z) (M := M) T).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft Unit =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft Unit ∘ₗ (recStep T).branch r :=
  branch_comm_of_commute (recStep_branch T r) (clsKraus_one_commute_hwDecProj E F hE _ _)

variable [Nonempty X] [Nonempty Z]

/-- **The steps of `runtimeR` off `A` commute with the decompressed projector of an event on the
cells of `A`.** -/
theorem runtimeR_step_comm_hwDecProj (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (hE : ∀ s, s ∈ E ↔ F s.1) (i : (recHwSpec X Z S M).Port) (hi : OffSector (Finset S × M) A i)
    (r : (recHwSpec X Z S M).Result i) :
    ((runtimeR m₀).step i).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).In i) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).Out i) ∘ₗ
        ((runtimeR m₀).step i).branch r :=
by
  rcases i with ((i | p) | p) | T
  · cases i <;> exact branch_comm_of_commute
      (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ _ r) (hwPort_commute_hwDecProj E _)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ p r)
      (hwReadKraus_commute_hwDecProj E F hE p r)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ p r)
      (hwProgKraus_commute_hwDecProj E (offHw_single_of_onA hF hi) hE p.cellIn_single r)
  · exact recStep_comm_hwDecProj E F hE T r

/-- **The steps of `runtimeR` off `A` commute with the sector.** -/
theorem runtimeR_step_comm_secProj (m₀ : Finset S × M) (A : Finset Z) (h : Z → X)
    (i : (recHwSpec X Z S M).Port) (hi : OffSector (Finset S × M) A i)
    (r : (recHwSpec X Z S M).Result i) :
    ((runtimeR m₀).step i).branch r ∘ₗ
        (MatrixMap.conj (secProj (Finset S × M) A h)).amplifyLeft ((recHwSpec X Z S M).In i) =
      (MatrixMap.conj (secProj (Finset S × M) A h)).amplifyLeft ((recHwSpec X Z S M).Out i) ∘ₗ
        ((runtimeR m₀).step i).branch r :=
  runtimeR_step_comm_hwDecProj m₀ (secSet _ A h) (onA_secEvent A h) (fun _ ↦ Iff.rfl) i hi r

end runtimeR

/-! ## Calls -/

section calls

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec)

/-- **A call of a port commuting with `conj Q` commutes with `conj Q`**, branchwise and applied:
`(R.queryStep i E ℓ).branch r (conj (1 ⊗ Q) ρ) = conj (1 ⊗ Q) ((R.queryStep i E ℓ).branch r ρ)`. -/
theorem queryStep_comm_of_step_comm (Q : Matrix R.D R.D ℂ) {i : spec.Port}
    (hc : ∀ r, (R.step i).branch r ∘ₗ (MatrixMap.conj Q).amplifyLeft (spec.In i) =
      (MatrixMap.conj Q).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r)
    {A : QReg} (E : QReg) (ℓ : A ≃ spec.In i × E) (r : spec.Result i)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    (R.queryStep i E ℓ).branch r (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ Q) ρ) =
      MatrixMap.conj ((1 : Matrix (spec.Out i × E) (spec.Out i × E) ℂ) ⊗ₖ Q)
        ((R.queryStep i E ℓ).branch r ρ) := by
  have e := LinearMap.congr_fun (intertwines_queryStep (R₁ := R) (R₂ := R)
    (V := MatrixMap.conj Q) hc E ℓ r) ρ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
    MatrixMap.amplifyLeft_conj] at e
  exact e

end calls

section runtimeRCalls

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S]
  {M : Type} [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z]

/-- **Pushing the decompressed projector of an event on the cells of `A` through a call of
`runtimeR` off `A`.** -/
theorem runtimeR_queryStep_conj_hwDecProj (m₀ : Finset S × M)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {A : Finset Z}
    {F : DbReg X Z → Prop} (hF : OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {i : (recHwSpec X Z S M).Port} (hi : OffSector (Finset S × M) A i) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ) :
    ((runtimeR m₀).queryStep i E' ℓ).branch r
        (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) ρ) =
      MatrixMap.conj ((1 : Matrix ((recHwSpec X Z S M).Out i × E')
          ((recHwSpec X Z S M).Out i × E') ℂ) ⊗ₖ hwDecProj E)
        (((runtimeR m₀).queryStep i E' ℓ).branch r ρ) :=
  queryStep_comm_of_step_comm (runtimeR m₀) (hwDecProj E)
    (fun r ↦ runtimeR_step_comm_hwDecProj m₀ E hF hE i hi r) E' ℓ r ρ

/-- **Pushing the sector through a call of `runtimeR` off `A`.** -/
theorem runtimeR_queryStep_conj_secProj (m₀ : Finset S × M) (A : Finset Z) (h : Z → X)
    {i : (recHwSpec X Z S M).Port} (hi : OffSector (Finset S × M) A i) {B : QReg} (E : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E) (r : (recHwSpec X Z S M).Result i)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ) :
    ((runtimeR m₀).queryStep i E ℓ).branch r
        (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj (Finset S × M) A h) ρ) =
      MatrixMap.conj ((1 : Matrix ((recHwSpec X Z S M).Out i × E)
          ((recHwSpec X Z S M).Out i × E) ℂ) ⊗ₖ secProj (Finset S × M) A h)
        (((runtimeR m₀).queryStep i E ℓ).branch r ρ) :=
  queryStep_comm_of_step_comm (runtimeR m₀) (secProj (Finset S × M) A h)
    (fun r ↦ runtimeR_step_comm_secProj m₀ A h i hi r) E ℓ r ρ

end runtimeRCalls

/-! ## The sector as a substate operation -/

section cut

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {B : Type} [Fintype B] [DecidableEq B]

theorem one_kron_hwDecProj_herm (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] :
    ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)ᴴ = (1 : Matrix B B ℂ) ⊗ₖ hwDecProj E := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_hwDecProj]

theorem one_kron_hwDecProj_idem (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] :
    ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) * ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) =
      (1 : Matrix B B ℂ) ⊗ₖ hwDecProj E := by
  rw [← mul_kronecker_mul, Matrix.one_mul, hwDecProj_mul_self]

/-- **The decompressed event `E` of a substate**: `ρ ↦ (1 ⊗ hwDecProj E) ρ (1 ⊗ hwDecProj E)`. -/
noncomputable def ecut (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) : SubState (B × HwReg X Z M) where
  matrix := MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) ρ.matrix
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_re_le_one := (trace_re_conj_proj_le (one_kron_hwDecProj_herm E)
    (one_kron_hwDecProj_idem E) ρ.posSemidef).trans ρ.trace_re_le_one

theorem ecut_matrix (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) :
    (ecut E ρ).matrix = MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E) ρ.matrix :=
  rfl

/-- **The sector of a substate**: `ρ ↦ (1 ⊗ Π) ρ (1 ⊗ Π)`, `Π = secProj M A h`. -/
noncomputable def cut (A : Finset Z) (h : Z → X) (ρ : SubState (B × HwReg X Z M)) :
    SubState (B × HwReg X Z M) :=
  ecut (secSet M A h) ρ

theorem cut_matrix (A : Finset Z) (h : Z → X) (ρ : SubState (B × HwReg X Z M)) :
    (cut A h ρ).matrix = MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj M A h) ρ.matrix :=
  rfl

/-- A decompressed event does not increase the weight. -/
theorem wt_ecut_le (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (ρ : SubState (B × HwReg X Z M)) : Cut.wt (ecut E ρ) ≤ Cut.wt ρ :=
  ENNReal.ofReal_le_ofReal (trace_re_conj_proj_le (one_kron_hwDecProj_herm E)
    (one_kron_hwDecProj_idem E) ρ.posSemidef)

/-- The sector does not increase the weight. -/
theorem wt_cut_le (A : Finset Z) (h : Z → X) (ρ : SubState (B × HwReg X Z M)) :
    Cut.wt (cut A h ρ) ≤ Cut.wt ρ :=
  wt_ecut_le _ ρ

/-- **A decompressed event on the cells of `A` commutes with the `retain` of a set invariant off
`A`.** -/
theorem retain_ecut (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {A : Finset Z}
    {F : DbReg X Z → Prop} (hF : OnA A F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (B × HwReg X Z M)} (hG : SecInvariant A G) (ρ : SubState (B × HwReg X Z M)) :
    Cut.retain G (ecut E ρ) = ecut E (Cut.retain G ρ) :=
  SubState.ext (conj_setProj_conj_hwDecProj_onA hF E hE hG ρ.matrix)

/-- **The sector commutes with the `retain` of a set invariant off `A`.** -/
theorem retain_cut (A : Finset Z) (h : Z → X) {G : Set (B × HwReg X Z M)}
    (hG : SecInvariant A G) (ρ : SubState (B × HwReg X Z M)) :
    Cut.retain G (cut A h ρ) = cut A h (Cut.retain G ρ) :=
  retain_ecut _ (onA_secEvent A h) (fun _ ↦ Iff.rfl) hG ρ

open scoped Classical in
/-- **The initial mass of a decompressed event** is its uniform probability over the total
tables, for a substate whose register starts at the empty databases. -/
theorem wt_ecut_basis (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop)
    (hE : ∀ s, s ∈ E ↔ F s.1) (b : Hw X Z × M) (σ : Matrix B B ℂ)
    (ρ : SubState (B × HwReg X Z M))
    (hρ : ρ.matrix = σ ⊗ₖ Matrix.single
      (((Database.empty, Database.empty, Database.empty), b) : HwReg X Z M)
        ((Database.empty, Database.empty, Database.empty), b) 1) :
    Cut.wt (ecut E ρ) = ENNReal.ofReal (σ.trace.re *
      (((Finset.univ.filter fun t ↦ F (ofFunDbs t)).card : ℝ) /
        Fintype.card ((Z → X) × (X → Z) × (X → Z)))) := by
  rw [Cut.wt, ecut_matrix, hρ, trace_conj_hwDecProj_basis E F hE b σ]

open scoped Classical in
/-- **The initial sector mass is uniform**, for a substate whose register starts at the empty
databases. -/
theorem wt_cut_basis [Nonempty X] [Nonempty Z] (A : Finset Z) (h : Z → X) (b : Hw X Z × M)
    (σ : Matrix B B ℂ) (ρ : SubState (B × HwReg X Z M))
    (hρ : ρ.matrix = σ ⊗ₖ Matrix.single
      (((Database.empty, Database.empty, Database.empty), b) : HwReg X Z M)
        ((Database.empty, Database.empty, Database.empty), b) 1) :
    Cut.wt (cut A h ρ) = ENNReal.ofReal (σ.trace.re * ((Fintype.card X : ℝ)⁻¹) ^ A.card) := by
  rw [Cut.wt, cut_matrix, hρ, trace_conj_secProj_basis A h b σ]

end cut

section cutRuntime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S]
  {M : Type} [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z]

/-- **Pushing a decompressed event on the cells of `A` through a call of `runtimeR` off `A`, on
substates.** -/
theorem runtimeR_post_ecut (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] {A : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A F)
    (hE : ∀ s, s ∈ E ↔ F s.1) {i : (recHwSpec X Z S M).Port}
    (hi : OffSector (Finset S × M) A i) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    (ρ : SubState (B × HwReg X Z (Finset S × M))) :
    ((runtimeR m₀).queryStep i E' ℓ).post (ecut E ρ) r =
      ecut E (((runtimeR m₀).queryStep i E' ℓ).post ρ r) :=
  SubState.ext (runtimeR_queryStep_conj_hwDecProj m₀ E hF hE hi E' ℓ r ρ.matrix)

/-- **Pushing the sector through a call of `runtimeR` off `A`, on substates.** -/
theorem runtimeR_post_cut (m₀ : Finset S × M) (A : Finset Z) (h : Z → X)
    {i : (recHwSpec X Z S M).Port} (hi : OffSector (Finset S × M) A i) {B : QReg} (E : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E) (r : (recHwSpec X Z S M).Result i)
    (ρ : SubState (B × HwReg X Z (Finset S × M))) :
    ((runtimeR m₀).queryStep i E ℓ).post (cut A h ρ) r =
      cut A h (((runtimeR m₀).queryStep i E ℓ).post ρ r) :=
  SubState.ext (runtimeR_queryStep_conj_secProj m₀ A h hi E ℓ r ρ.matrix)

open scoped Classical in
/-- **The initial mass of a decompressed event in `runtimeR`** is its uniform probability over
the total tables times the trace. -/
theorem trace_conj_hwDecProj_init (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop) (hE : ∀ s, s ∈ E ↔ F s.1) {B : Type}
    [Fintype B] [DecidableEq B] (σ : Matrix B B ℂ) :
    (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)).trace.re =
      σ.trace.re * (((Finset.univ.filter fun t ↦ F (ofFunDbs t)).card : ℝ) /
        Fintype.card ((Z → X) × (X → Z) × (X → Z))) := by
  change (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ hwDecProj E)
    (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) :
      HwReg X Z (Finset S × M))).matrix)).trace.re = _
  rw [SubState.matrix_basis]
  exact trace_conj_hwDecProj_basis E F hE (hwEmpty X Z, m₀) σ

/-- **The initial sector mass of `runtimeR` is uniform**: `|X|⁻¹ ^ #A` times the trace. -/
theorem trace_conj_secProj_init (m₀ : Finset S × M) (A : Finset Z) (h : Z → X) {B : Type}
    [Fintype B] [DecidableEq B] (σ : Matrix B B ℂ) :
    (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj (Finset S × M) A h)
      (σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix)).trace.re =
      σ.trace.re * ((Fintype.card X : ℝ)⁻¹) ^ A.card := by
  classical
  change (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj (Finset S × M) A h)
    (σ ⊗ₖ (SubState.basis (((Database.empty, Database.empty, Database.empty), hwEmpty X Z, m₀) :
      HwReg X Z (Finset S × M))).matrix)).trace.re = _
  rw [SubState.matrix_basis]
  exact trace_conj_secProj_basis A h (hwEmpty X Z, m₀) σ

open scoped Classical in
/-- **The initial mass of a decompressed event in `runtimeR`, on substates.** -/
theorem wt_ecut_init (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop) (hE : ∀ s, s ∈ E ↔ F s.1) {B : Type}
    [Fintype B] [DecidableEq B] (σ : Matrix B B ℂ) (ρ : SubState (B × HwReg X Z (Finset S × M)))
    (hρ : ρ.matrix = σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) :
    Cut.wt (ecut E ρ) = ENNReal.ofReal (σ.trace.re *
      (((Finset.univ.filter fun t ↦ F (ofFunDbs t)).card : ℝ) /
        Fintype.card ((Z → X) × (X → Z) × (X → Z)))) := by
  rw [Cut.wt, ecut_matrix, hρ]
  exact congrArg ENNReal.ofReal (trace_conj_hwDecProj_init m₀ E F hE σ)

/-- **The initial sector mass of `runtimeR`, on substates.** -/
theorem wt_cut_init (m₀ : Finset S × M) (A : Finset Z) (h : Z → X) {B : Type} [Fintype B]
    [DecidableEq B] (σ : Matrix B B ℂ) (ρ : SubState (B × HwReg X Z (Finset S × M)))
    (hρ : ρ.matrix = σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) :
    Cut.wt (cut A h ρ) = ENNReal.ofReal (σ.trace.re * ((Fintype.card X : ℝ)⁻¹) ^ A.card) := by
  rw [Cut.wt, cut_matrix, hρ]
  exact congrArg ENNReal.ofReal (trace_conj_secProj_init m₀ A h σ)

end cutRuntime

/-! ## Runs -/

section runs

variable {spec : QuantumOracleSpec.{u₁, v₁}} {L : LocalSig.{u, v}} (I : L.Interp)
  {Ω : QReg → Type w} {A : QReg}

/-- **A fixed point of a commuting `conj Q` stays fixed along a run.** If every port `i` with
`good i` commutes with `conj Q`, every call of the run of `x` from `ρ` is of such a port, and
`1 ⊗ Q` fixes `ρ`, then every call is presented an operator fixed by `1 ⊗ Q` (on the runtime
register, framed by the remainder). -/
theorem forallQueries_conj_fixed (R : QuantumRuntime spec) (Q : Matrix R.D R.D ℂ)
    (good : spec.Port → Prop)
    (hc : ∀ i, good i → ∀ r, (R.step i).branch r ∘ₗ (MatrixMap.conj Q).amplifyLeft (spec.In i) =
      (MatrixMap.conj Q).amplifyLeft (spec.Out i) ∘ₗ (R.step i).branch r)
    {P : ∀ (i : spec.Port) (E : QReg),
      Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ → Prop}
    (hP : ∀ i E σ, P i E σ → good i) {x : QuantumComp L spec Ω A}
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hx : R.ForallQueries I P x ρ)
    (hfix : (MatrixMap.conj Q).amplifyLeft A ρ = ρ) :
    R.ForallQueries I (fun i E σ ↦ P i E σ ∧
      ((MatrixMap.conj Q).amplifyLeft (spec.In i)).amplify E σ = σ) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ _ => trivial
  | primBind B o k ih =>
    intro b
    refine ih b (hx b) ?_
    have e : ((I o).frame R.D).branch b ((MatrixMap.conj Q).amplifyLeft B ρ) =
        (MatrixMap.conj Q).amplifyLeft _ (((I o).frame R.D).branch b ρ) :=
      LinearMap.congr_fun
        (MatrixMap.amplify_comp_amplifyLeft ((I o).branch b) (MatrixMap.conj Q)) ρ
    rw [← e, hfix]
  | queryBind B i E ℓ k ih =>
    refine ⟨⟨hx.1, ?_⟩, fun r ↦ ih r (hx.2 r) ?_⟩
    · have e : (SubInstrument.relabel (queryEquivIn ℓ R.D)).branch ()
            ((MatrixMap.conj Q).amplifyLeft B ρ) =
          ((MatrixMap.conj Q).amplifyLeft (spec.In i)).amplify E
            ((SubInstrument.relabel (queryEquivIn ℓ R.D)).branch () ρ) :=
        LinearMap.congr_fun (intertwines_relabel_queryEquivIn (MatrixMap.conj Q) ℓ ()) ρ
      rw [← e, hfix]
    · have e : (R.queryStep i E ℓ).branch r ((MatrixMap.conj Q).amplifyLeft B ρ) =
          (MatrixMap.conj Q).amplifyLeft _ ((R.queryStep i E ℓ).branch r ρ) :=
        LinearMap.congr_fun (intertwines_queryStep (fun r ↦ hc i (hP _ _ _ hx.1) r) E ℓ r) ρ
      rw [← e, hfix]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {S : Type} [Fintype S] [DecidableEq S]
  {M : Type} [Fintype M] [DecidableEq M] [Nonempty X] [Nonempty Z]

/-- **The sector persists along runs of `runtimeR` off `A`**: from an operator fixed by the
sector, along a run whose every call is off `A`, every call is presented a sector-fixed
operator. -/
theorem forallQueries_secFixed_runtimeR (m₀ : Finset S × M) (A' : Finset Z) (h : Z → X)
    {P : ∀ (i : (recHwSpec X Z S M).Port) (E : QReg),
      Matrix (((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D) × E)
        (((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D) × E) ℂ → Prop}
    (hP : ∀ i E σ, P i E σ → OffSector (Finset S × M) A' i)
    {x : QuantumComp L (recHwSpec X Z S M) Ω A}
    {ρ : Matrix (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (A × (runtimeR (X := X) (Z := Z) m₀).D) ℂ}
    (hx : (runtimeR m₀).ForallQueries I P x ρ)
    (hfix : (MatrixMap.conj (secProj (Finset S × M) A' h)).amplifyLeft A ρ = ρ) :
    (runtimeR m₀).ForallQueries I (fun i E σ ↦ P i E σ ∧
      ((MatrixMap.conj (secProj (Finset S × M) A' h)).amplifyLeft
        ((recHwSpec X Z S M).In i)).amplify E σ = σ) x ρ :=
  forallQueries_conj_fixed I (runtimeR m₀) (secProj (Finset S × M) A' h)
    (OffSector (Finset S × M) A') (fun i hi r ↦ runtimeR_step_comm_secProj m₀ A' h i hi r) hP hx
    hfix

/-- **A decompressed event on the cells of `A` persists along runs of `runtimeR` off `A`**: from
an operator fixed by it (or annihilated by it: `Quantum.Sponge.forallQueries_conj_eq_zero` with
`runtimeR_step_comm_hwDecProj`), every call is presented an operator fixed by it. -/
theorem forallQueries_decFixed_runtimeR (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] {A' : Finset Z} {F : DbReg X Z → Prop} (hF : OnA A' F)
    (hE : ∀ s, s ∈ E ↔ F s.1)
    {P : ∀ (i : (recHwSpec X Z S M).Port) (E : QReg),
      Matrix (((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D) × E)
        (((recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D) × E) ℂ → Prop}
    (hP : ∀ i E σ, P i E σ → OffSector (Finset S × M) A' i)
    {x : QuantumComp L (recHwSpec X Z S M) Ω A}
    {ρ : Matrix (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (A × (runtimeR (X := X) (Z := Z) m₀).D) ℂ}
    (hx : (runtimeR m₀).ForallQueries I P x ρ)
    (hfix : (MatrixMap.conj (hwDecProj E)).amplifyLeft A ρ = ρ) :
    (runtimeR m₀).ForallQueries I (fun i E' σ ↦ P i E' σ ∧
      ((MatrixMap.conj (hwDecProj E)).amplifyLeft
        ((recHwSpec X Z S M).In i)).amplify E' σ = σ) x ρ :=
  forallQueries_conj_fixed I (runtimeR m₀) (hwDecProj E) (OffSector (Finset S × M) A')
    (fun i hi r ↦ runtimeR_step_comm_hwDecProj m₀ E hF hE i hi r) hP hx hfix

end runs

/-! ## Reads of the cells of `A` on the sector -/

section reads

/-- A diagonal operator equal to one on the support of `ρ` fixes `ρ`. -/
theorem conj_diagonal_eq_of_support {N : Type} [Fintype N] [DecidableEq N] (p : N → Prop)
    [DecidablePred p] {ρ : Matrix N N ℂ} (hρ : ∀ a b, ρ a b ≠ 0 → p a ∧ p b) :
    MatrixMap.conj (diagonal fun a ↦ if p a then (1 : ℂ) else 0) ρ = ρ := by
  rw [MatrixMap.conj_apply, diagonal_conjTranspose]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases hab : ρ a b = 0
  · rw [hab, mul_zero, zero_mul]
  · obtain ⟨ha, hb⟩ := hρ a b hab
    simp [ha, hb]

/-- **A call whose step branch has a Kraus operator annihilated by `1 ⊗ V` annihilates every
operator in the image of `conj (1 ⊗ V)`.** -/
theorem queryStep_branch_conj_eq_zero {spec : QuantumOracleSpec.{u₁, v₁}}
    (R : QuantumRuntime spec) {i : spec.Port} {r : spec.Result i}
    {K : Matrix (spec.Out i × R.D) (spec.In i × R.D) ℂ}
    (hb : (R.step i).branch r = MatrixMap.conj K) {V : Matrix R.D R.D ℂ}
    (hK : K * ((1 : Matrix (spec.In i) (spec.In i) ℂ) ⊗ₖ V) = 0) {B : QReg} (E : QReg)
    (ℓ : B ≃ spec.In i × E) (ρ : Matrix (B × R.D) (B × R.D) ℂ) :
    (R.queryStep i E ℓ).branch r ((MatrixMap.conj V).amplifyLeft B ρ) = 0 := by
  have e : (SubInstrument.relabel (queryEquivIn ℓ R.D)).branch ()
        ((MatrixMap.conj V).amplifyLeft B ρ) =
      ((MatrixMap.conj V).amplifyLeft (spec.In i)).amplify E
        ((SubInstrument.relabel (queryEquivIn ℓ R.D)).branch () ρ) :=
    LinearMap.congr_fun (intertwines_relabel_queryEquivIn (MatrixMap.conj V) ℓ ()) ρ
  rw [queryStep_branch_apply, e, DSubInstrument.branch_frame_apply, hb,
    ← LinearMap.comp_apply (MatrixMap.amplify (MatrixMap.conj K) E), ← MatrixMap.amplify_comp,
    MatrixMap.amplifyLeft_conj, ← MatrixMap.conj_mul, hK]
  have h0 : ∀ σ : Matrix ((spec.In i × R.D) × E) ((spec.In i × R.D) × E) ℂ,
      (MatrixMap.conj (0 : Matrix (spec.Out i × R.D) (spec.In i × R.D) ℂ)).amplify E σ = 0 :=
    fun σ ↦ by
      ext a b
      rw [MatrixMap.amplify_apply, MatrixMap.conj_apply]
      simp
  rw [h0]
  exact map_zero _

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

variable (M) in
/-- The projector on the registers whose cell `z` of `h` is not hardwired. -/
def freeH (z : Z) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun s ↦ if s.2.1.1 z = none then 1 else 0

/-- An operator supported where cell `z` of `h` is not hardwired is fixed by `1 ⊗ freeH z`. -/
theorem conj_freeH_eq {B : Type} [Fintype B] [DecidableEq B] (z : Z)
    {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (hfree : QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2.2.1.1 z) {none} ρ) :
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ freeH M z) ρ = ρ := by
  rw [freeH, one_kron_diagonal_snd]
  exact conj_diagonal_eq_of_support (fun a : B × HwReg X Z M ↦ a.2.2.1.1 z = none)
    fun a b hab ↦ ⟨Set.mem_singleton_iff.mp (hfree a b hab).1,
      Set.mem_singleton_iff.mp (hfree a b hab).2⟩

/-- The sector of an operator not hardwired at `z` is its image under `conj (Π · freeH z)`. -/
theorem conj_secProj_eq_of_free {B : Type} [Fintype B] [DecidableEq B] (A : Finset Z)
    (h : Z → X) (z : Z) {ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (hfree : QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2.2.1.1 z) {none} ρ) :
    MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj M A h) ρ =
      (MatrixMap.conj (secProj M A h * freeH M z)).amplifyLeft B ρ := by
  conv_lhs => rw [← conj_freeH_eq z hfree]
  rw [← LinearMap.comp_apply (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj M A h)),
    ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, MatrixMap.amplifyLeft_conj]

/-- **A read of a free cell `z ∈ A` on the sector is deterministic**, as Kraus operators: the
read with an outcome other than `some (h z)` annihilates the sector of the free registers. -/
theorem readKrausH_secProj_freeH_eq_zero (A : Finset Z) (h : Z → X) {z : Z} (hz : z ∈ A)
    (upd : M → Option X → M) (r : Option X × M) (hr : r.1 ≠ some (h z)) :
    hwReadKraus (.readH z upd) r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ (secProj M A h * freeH M z)) =
      0 := by
  rw [← Matrix.one_mul (1 : Matrix Unit Unit ℂ), mul_kronecker_mul, ← Matrix.mul_assoc]
  exact readKrausH_secProj_eq_zero A h hz upd r hr

/-- **A read of a free cell `z ∈ A` is deterministic on the sector.** In the hardwired runtime
extended by `step`, a call of `readH z upd` on the sector of an operator whose cell `z` of `h` is
not hardwired has zero branch at every outcome `r` with `r.1 ≠ some (h z)`. -/
theorem queryStep_readH_conj_secProj_eq_zero {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z)
    (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (A : Finset Z) (h : Z → X) {z : Z} (hz : z ∈ A) (upd : M → Option X → M)
    (r : Option X × M) (hr : r.1 ≠ some (h z)) {B : QReg} (E' : QReg)
    (ℓ : B ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ)
    (hfree : QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2.2.1.1 z) {none} ρ) :
    (((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep
        (.inl (.inl (.inr (.readH z upd)))) E' ℓ).branch r
      (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj M A h) ρ) = 0 := by
  rw [conj_secProj_eq_of_free A h z hfree]
  exact queryStep_branch_conj_eq_zero _ (spongeHardwiredRuntime_step_read W₀ m₀ (.readH z upd) r)
    (readKrausH_secProj_freeH_eq_zero A h hz upd r hr) E' ℓ ρ

variable {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  [Nonempty X] [Nonempty Z]

/-- **A read of a free cell `z ∈ A` is deterministic on the sector, in `runtimeR`.** -/
theorem runtimeR_queryStep_readH_conj_secProj_eq_zero (m₀ : Finset S × M') (A : Finset Z)
    (h : Z → X) {z : Z} (hz : z ∈ A) (upd : Finset S × M' → Option X → Finset S × M')
    (r : Option X × (Finset S × M')) (hr : r.1 ≠ some (h z)) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M').In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : Matrix (B × HwReg X Z (Finset S × M')) (B × HwReg X Z (Finset S × M')) ℂ)
    (hfree : QuerySupportedOn (fun a : B × HwReg X Z (Finset S × M') ↦ a.2.2.1.1 z) {none} ρ) :
    ((runtimeR m₀).queryStep (.inl (.inl (.inr (.readH z upd)))) E' ℓ).branch r
      (MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ secProj (Finset S × M') A h) ρ) = 0 := by
  have hb : ((runtimeR m₀).step (.inl (.inl (.inr (.readH z upd))))).branch r =
      MatrixMap.conj (hwReadKraus (.readH z upd) r) :=
    spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r
  rw [conj_secProj_eq_of_free A h z hfree]
  exact queryStep_branch_conj_eq_zero _ hb (readKrausH_secProj_freeH_eq_zero A h hz upd r hr)
    E' ℓ ρ

/-- **A read of a free cell `z ∈ A` is deterministic on the sector, in `runtimeR`, on
substates**: the post-call substate at an outcome other than `some (h z)` is zero. -/
theorem runtimeR_post_readH_cut_eq_zero (m₀ : Finset S × M') (A : Finset Z) (h : Z → X) {z : Z}
    (hz : z ∈ A) (upd : Finset S × M' → Option X → Finset S × M') (r : Option X × (Finset S × M'))
    (hr : r.1 ≠ some (h z)) {B : QReg} (E' : QReg)
    (ℓ : B ≃ (recHwSpec X Z S M').In (.inl (.inl (.inr (.readH z upd)))) × E')
    (ρ : SubState (B × HwReg X Z (Finset S × M')))
    (hfree : QuerySupportedOn (fun a : B × HwReg X Z (Finset S × M') ↦ a.2.2.1.1 z) {none}
      ρ.matrix) :
    Cut.wt (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readH z upd)))) E' ℓ).post
      (cut A h ρ) r) = 0 := by
  have e : (((runtimeR m₀).queryStep (.inl (.inl (.inr (.readH z upd)))) E' ℓ).post
      (cut A h ρ) r).matrix = 0 :=
    runtimeR_queryStep_readH_conj_secProj_eq_zero m₀ A h hz upd r hr E' ℓ ρ.matrix hfree
  rw [Cut.wt, e, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end reads

end leanSphincs.QuantumGame.StaticWave.Sector

end
