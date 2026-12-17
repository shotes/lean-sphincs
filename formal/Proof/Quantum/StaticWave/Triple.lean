module

public import Proof.Quantum.StaticWave.TripleProj
public import Proof.Quantum.StaticWave.SectorCut

@[expose] public section

/-!
# Decompressed events on a registry commute with the runs that do not program it

For a registry `B : Registry X Z` of cells of `h`, `k`, `k'` and an event `F` on database triples
looking only at `B` (`On B F`), the decompressed projector `hwDecProj E`, `E = {s | F s.1}` (a
union of patterns, not only a product event), commutes with every port of the hardwired runtime
extended by commuting ports (in particular `runtimeR`) other than a program of a cell of `B`
(`OffTriple`): sponge calls, reads of any cell, record ports and programs outside `B`.

* **Steps and calls** (`extend_step_comm_hwDecProj3`, `runtimeR_step_comm_hwDecProj3`,
  `runtimeR_queryStep_conj_hwDecProj3`, `runtimeR_post_ecut3`).
* **Clear projections** (`retain_ecut3`): the `retain` of a set invariant off `B`.
* **Zero-charge runs** (`preserves_run₂_ecut3`): for any charge `κ` with
  `κ i = 0 → OffTriple B i`.
* **Reads are deterministic on the event** (`runtimeR_queryStep_read_conj_hwDecProj_eq_zero`,
  `queryStep_read_conj_hwDecProj_eq_zero`): a read of a non-hardwired cell, at an outcome which no
  database of the event has at that cell (`hout`), has zero branch; for the registry sector the
  outcome is the held value on all three channels (`hout_readH`, `hout_readK`, `hout_readK'`).
* **The initial weight** (`wt_ecut_secSet3_init`; any event: `Sector.wt_ecut_init`).
-/

open Matrix IPFunctor
open scoped Kronecker ENNReal ComplexOrder

namespace leanSphincs.QuantumGame.StaticWave.Triple

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Xmss.Assembly

/-! ## Ports off the registry -/

section ports

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- A program port **off `B`**: it does not program a cell of `B`. -/
def ProgOff (B : Registry X Z) : HwProg X Z → Prop
  | .programH z _ => z ∉ B.1
  | .programK x _ => x ∉ B.2.1
  | .programK' x _ => x ∉ B.2.2

variable (M : Type) in
/-- **The ports off `B`** of the hardwired runtime extended by `t`: every port but a program of a
cell of `B`. -/
def OffTriple {t : QuantumOracleSpec.{0, 0}} (B : Registry X Z) :
    ((hwSpec X Z M).sum t).Port → Prop
  | .inl (.inr p) => ProgOff B p
  | _ => True

omit [Fintype X] [Fintype Z] in
/-- An event on `B` is determined off the single-cell data of a program off `B`. -/
theorem offHw_single_of_on {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    {p : HwProg X Z} (hp : ProgOff B p) : OffHw p.single F := by
  intro D D' h₁ h₂ h₃
  cases p with
  | programH z' v =>
    refine hF D D' (fun z hz ↦ h₁ z ?_) (fun x _ ↦ h₂ x rfl) (fun x _ ↦ h₃ x rfl)
    have hne : z ≠ z' := fun e ↦ hp (e ▸ hz)
    simp [HwProg.single, hne]
  | programK x' v =>
    refine hF D D' (fun z _ ↦ h₁ z rfl) (fun x hx ↦ h₂ x ?_) (fun x _ ↦ h₃ x rfl)
    have hne : x ≠ x' := fun e ↦ hp (e ▸ hx)
    simp [HwProg.single, hne]
  | programK' x' v =>
    refine hF D D' (fun z _ ↦ h₁ z rfl) (fun x _ ↦ h₂ x rfl) (fun x hx ↦ h₃ x ?_)
    have hne : x ≠ x' := fun e ↦ hp (e ▸ hx)
    simp [HwProg.single, hne]

variable [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- **Every port off `B` commutes with the decompressed projector of an event on `B`**, in the
hardwired runtime extended by ports commuting with it. -/
theorem extend_step_comm_hwDecProj3 {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z) (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {B : Registry X Z} {F : DbReg X Z → Prop}
    (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1)
    (hstep : ∀ j r, (step j).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft (t.In j) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft (t.Out j) ∘ₗ (step j).branch r)
    (i : ((hwSpec X Z M).sum t).Port) (hi : OffTriple M B i)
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
      (hwProgKraus_commute_hwDecProj E (offHw_single_of_on hF hi) hE p.cellIn_single r)
  · exact hstep j r

end ports

/-! ## Runtime 2 with record ports -/

section runtimeR

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]

/-- **The steps of `runtimeR` off `B` commute with the decompressed projector of an event on
`B`.** -/
theorem runtimeR_step_comm_hwDecProj3 (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (hE : ∀ s, s ∈ E ↔ F s.1) (i : (recHwSpec X Z S M).Port) (hi : OffTriple (Finset S × M) B i)
    (r : (recHwSpec X Z S M).Result i) :
    ((runtimeR m₀).step i).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).In i) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).Out i) ∘ₗ
        ((runtimeR m₀).step i).branch r := by
  rcases i with ((i | p) | p) | T
  · cases i <;> exact branch_comm_of_commute
      (spongeHardwiredRuntime_step_sponge (hwEmpty X Z) m₀ _ r) (hwPort_commute_hwDecProj E _)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ p r)
      (hwReadKraus_commute_hwDecProj E F hE p r)
  · exact branch_comm_of_commute (spongeHardwiredRuntime_step_prog (hwEmpty X Z) m₀ p r)
      (hwProgKraus_commute_hwDecProj E (offHw_single_of_on hF hi) hE p.cellIn_single r)
  · exact Sector.recStep_comm_hwDecProj E F hE T r

/-- **Pushing the decompressed projector of an event on `B` through a call of `runtimeR` off
`B`.** -/
theorem runtimeR_queryStep_conj_hwDecProj3 (m₀ : Finset S × M)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {B : Registry X Z}
    {F : DbReg X Z → Prop} (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {i : (recHwSpec X Z S M).Port} (hi : OffTriple (Finset S × M) B i) {A : QReg} (E' : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    (ρ : Matrix (A × HwReg X Z (Finset S × M)) (A × HwReg X Z (Finset S × M)) ℂ) :
    ((runtimeR m₀).queryStep i E' ℓ).branch r
        (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj E) ρ) =
      MatrixMap.conj ((1 : Matrix ((recHwSpec X Z S M).Out i × E')
          ((recHwSpec X Z S M).Out i × E') ℂ) ⊗ₖ hwDecProj E)
        (((runtimeR m₀).queryStep i E' ℓ).branch r ρ) :=
  Sector.queryStep_comm_of_step_comm (runtimeR m₀) (hwDecProj E)
    (fun r ↦ runtimeR_step_comm_hwDecProj3 m₀ E hF hE i hi r) E' ℓ r ρ

/-- **Pushing a decompressed event on `B` through a call of `runtimeR` off `B`, on
substates.** -/
theorem runtimeR_post_ecut3 (m₀ : Finset S × M) (E : Set (HwReg X Z (Finset S × M)))
    [DecidablePred (· ∈ E)] {B : Registry X Z} {F : DbReg X Z → Prop} (hF : On B F)
    (hE : ∀ s, s ∈ E ↔ F s.1) {i : (recHwSpec X Z S M).Port}
    (hi : OffTriple (Finset S × M) B i) {A : QReg} (E' : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E') (r : (recHwSpec X Z S M).Result i)
    (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    ((runtimeR m₀).queryStep i E' ℓ).post (Sector.ecut E ρ) r =
      Sector.ecut E (((runtimeR m₀).queryStep i E' ℓ).post ρ r) :=
  SubState.ext (runtimeR_queryStep_conj_hwDecProj3 m₀ E hF hE hi E' ℓ r ρ.matrix)

/-- The steps of zero charge commute with every decompressed event on `B`. -/
theorem runtimeR_step_comm_of_charge3 (m₀ : Finset S × M) {B : Registry X Z}
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {F : DbReg X Z → Prop}
    (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1) (i : (recHwSpec X Z S M).Port) (hi : κ i = 0)
    (r : (recHwSpec X Z S M).Result i) :
    ((runtimeR m₀).step i).branch r ∘ₗ
        (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).In i) =
      (MatrixMap.conj (hwDecProj E)).amplifyLeft ((recHwSpec X Z S M).Out i) ∘ₗ
        ((runtimeR m₀).step i).branch r :=
  runtimeR_step_comm_hwDecProj3 m₀ E hF hE i (hκ i hi) r

/-- **A zero-charge two-register run of `runtimeR` preserves every decompressed event on `B`.** -/
theorem preserves_run₂_ecut3 (m₀ : Finset S × M) {B : Registry X Z}
    (κ : (recHwSpec X Z S M).Port → ℕ) (hκ : ∀ i, κ i = 0 → OffTriple (Finset S × M) B i)
    (E : Set (HwReg X Z (Finset S × M))) [DecidablePred (· ∈ E)] {F : DbReg X Z → Prop}
    (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1) {A C : QReg} {β : Type}
    (x : QComp (recHwSpec X Z S M) A C β) (hx : IFreeM.IsChargeBound x (portCharge κ) 0)
    (a : β) (ρ : SubState (A × HwReg X Z (Finset S × M))) :
    ((runtimeR m₀).run₂ .instruments x).post (Sector.ecut E ρ) a =
      Sector.ecut E (((runtimeR m₀).run₂ .instruments x).post ρ a) :=
  SubState.ext (Sector.run₂_branch_conj_of_charge_zero LocalSig.Interp.instruments (runtimeR m₀)
    (hwDecProj E) κ (runtimeR_step_comm_of_charge3 m₀ κ hκ E hF hE) x hx a ρ.matrix)

end runtimeR

/-! ## Clear projections -/

section clear

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]
  {A : Type} [Fintype A] [DecidableEq A]

/-- **A decompressed event on `B` commutes with the `retain` of a set invariant off `B`.** -/
theorem retain_ecut3 (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] {B : Registry X Z}
    {F : DbReg X Z → Prop} (hF : On B F) (hE : ∀ s, s ∈ E ↔ F s.1)
    {G : Set (A × HwReg X Z M)} (hG : Invariant B G) (ρ : SubState (A × HwReg X Z M)) :
    Cut.retain G (Sector.ecut E ρ) = Sector.ecut E (Cut.retain G ρ) :=
  SubState.ext (conj_setProj_conj_hwDecProj_on hF E hE hG ρ.matrix)

end clear

/-! ## Reads on the event -/

section reads

/-- The image of an operator fixed by `conj (1 ⊗ W)` under `conj (1 ⊗ P)`. -/
theorem conj_one_kron_eq_of_fix {N A : Type} [Fintype N] [DecidableEq N] [Fintype A]
    [DecidableEq A] (P W : Matrix N N ℂ) {ρ : Matrix (A × N) (A × N) ℂ}
    (hfix : MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ W) ρ = ρ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ P) ρ = (MatrixMap.conj (P * W)).amplifyLeft A ρ := by
  conv_lhs => rw [← hfix]
  rw [← LinearMap.comp_apply (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ P)),
    ← MatrixMap.conj_mul, ← mul_kronecker_mul, Matrix.one_mul, MatrixMap.amplifyLeft_conj]

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type} [Fintype M] [DecidableEq M]

/-- The projector on the registers where the cell of the read `c` is not hardwired. -/
def freeProj (c : HwRead X Z M) : Matrix (HwReg X Z M) (HwReg X Z M) ℂ :=
  diagonal fun s ↦ if c.Free s.2 then 1 else 0

/-- An operator supported where the cell of `c` is not hardwired is fixed by `1 ⊗ freeProj c`. -/
theorem conj_freeProj_eq {A : Type} [Fintype A] [DecidableEq A] (c : HwRead X Z M)
    {ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ}
    (hfree : QuerySupportedOn (fun a : A × HwReg X Z M ↦ a.2.2) {b | c.Free b} ρ) :
    MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ freeProj c) ρ = ρ := by
  rw [freeProj, one_kron_diagonal_snd]
  exact Sector.conj_diagonal_eq_of_support (fun a : A × HwReg X Z M ↦ c.Free a.2.2) hfree

/-- **A read outside the event, on a free cell, annihilates the event**, as Kraus operators. -/
theorem hwReadKraus_hwDecProj_freeProj_eq_zero (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)]
    (F : DbReg X Z → Prop) (hE : ∀ s, s ∈ E ↔ F s.1) (c : HwRead X Z M) (r : c.Result)
    (hout : ∀ D, c.Hit r D → ¬ F D) :
    hwReadKraus c r * ((1 : Matrix Unit Unit ℂ) ⊗ₖ (hwDecProj E * freeProj c)) = 0 := by
  rw [one_kron_mul, ← Matrix.mul_assoc, ← hwReadKraus_commute_hwDecProj E F hE c r]
  exact hwDecProj_mul_hwReadKraus_mul_eq_zero E F hE c r hout

/-- **A read is deterministic on the event**: in the hardwired runtime extended by `step`, a read
of a non-hardwired cell at an outcome which no database of the event has has zero branch on the
event. -/
theorem queryStep_read_conj_hwDecProj_eq_zero {t : QuantumOracleSpec.{0, 0}} (W₀ : Hw X Z)
    (m₀ : M)
    (step : ∀ j : t.Port, SubInstrument (t.In j × (spongeHardwiredRuntime X Z W₀ m₀).D)
      (t.Out j × (spongeHardwiredRuntime X Z W₀ m₀).D) (t.Result j))
    (E : Set (HwReg X Z M)) [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop)
    (hE : ∀ s, s ∈ E ↔ F s.1) (c : HwRead X Z M) (r : c.Result)
    (hout : ∀ D, c.Hit r D → ¬ F D) {A : QReg} (E' : QReg)
    (ℓ : A ≃ ((hwSpec X Z M).sum t).In (.inl (.inl (.inr c))) × E')
    (ρ : Matrix (A × HwReg X Z M) (A × HwReg X Z M) ℂ)
    (hfree : QuerySupportedOn (fun a : A × HwReg X Z M ↦ a.2.2) {b | c.Free b} ρ) :
    (((spongeHardwiredRuntime X Z W₀ m₀).extend step).queryStep (.inl (.inl (.inr c))) E' ℓ).branch
      r (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj E) ρ) = 0 := by
  rw [conj_one_kron_eq_of_fix (hwDecProj E) (freeProj c) (conj_freeProj_eq c hfree)]
  exact Sector.queryStep_branch_conj_eq_zero _ (spongeHardwiredRuntime_step_read W₀ m₀ c r)
    (hwReadKraus_hwDecProj_freeProj_eq_zero E F hE c r hout) E' ℓ ρ

/-- A read of `h` at `z ∈ B.1` with an outcome other than the held value `some (t.1 z)` is outside
the registry sector. -/
theorem hout_readH {B : Registry X Z} {t : (Z → X) × (X → Z) × (X → Z)} {z : Z} (hz : z ∈ B.1)
    (upd : M → Option X → M) (r : Option X × M) (hr : r.1 ≠ some (t.1 z)) :
    ∀ D, (HwRead.readH z upd : HwRead X Z M).Hit r D → ¬ SecEvent3 B t D :=
  fun _ hD hs ↦ hr (hD.symm.trans (hs.1 z hz))

/-- A read of `k` at `x ∈ B.2.1` with an outcome other than the held value is outside the
registry sector. -/
theorem hout_readK {B : Registry X Z} {t : (Z → X) × (X → Z) × (X → Z)} {x : X} (hx : x ∈ B.2.1)
    (upd : M → Option Z → M) (r : Option Z × M) (hr : r.1 ≠ some (t.2.1 x)) :
    ∀ D, (HwRead.readK x upd : HwRead X Z M).Hit r D → ¬ SecEvent3 B t D :=
  fun _ hD hs ↦ hr (hD.symm.trans (hs.2.1 x hx))

/-- A read of `k'` at `x ∈ B.2.2` with an outcome other than the held value is outside the
registry sector. -/
theorem hout_readK' {B : Registry X Z} {t : (Z → X) × (X → Z) × (X → Z)} {x : X}
    (hx : x ∈ B.2.2) (upd : M → Option Z → M) (r : Option Z × M) (hr : r.1 ≠ some (t.2.2 x)) :
    ∀ D, (HwRead.readK' x upd : HwRead X Z M).Hit r D → ¬ SecEvent3 B t D :=
  fun _ hD hs ↦ hr (hD.symm.trans (hs.2.2 x hx))

variable [Nonempty X] [Nonempty Z] {S : Type} [Fintype S] [DecidableEq S] {M' : Type}
  [Fintype M'] [DecidableEq M']

/-- **A read is deterministic on the event, in `runtimeR`.** -/
theorem runtimeR_queryStep_read_conj_hwDecProj_eq_zero (m₀ : Finset S × M')
    (E : Set (HwReg X Z (Finset S × M'))) [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop)
    (hE : ∀ s, s ∈ E ↔ F s.1) (c : HwRead X Z (Finset S × M')) (r : c.Result)
    (hout : ∀ D, c.Hit r D → ¬ F D) {A : QReg} (E' : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M').In (.inl (.inl (.inr c))) × E')
    (ρ : Matrix (A × HwReg X Z (Finset S × M')) (A × HwReg X Z (Finset S × M')) ℂ)
    (hfree : QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M') ↦ a.2.2) {b | c.Free b} ρ) :
    ((runtimeR m₀).queryStep (.inl (.inl (.inr c))) E' ℓ).branch r
      (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ hwDecProj E) ρ) = 0 := by
  have hb : ((runtimeR m₀).step (.inl (.inl (.inr c)))).branch r =
      MatrixMap.conj (hwReadKraus c r) :=
    spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ c r
  rw [conj_one_kron_eq_of_fix (hwDecProj E) (freeProj c) (conj_freeProj_eq c hfree)]
  exact Sector.queryStep_branch_conj_eq_zero _ hb
    (hwReadKraus_hwDecProj_freeProj_eq_zero E F hE c r hout) E' ℓ ρ

/-- **A read is deterministic on the event, in `runtimeR`, on substates.** -/
theorem runtimeR_post_read_ecut_eq_zero (m₀ : Finset S × M')
    (E : Set (HwReg X Z (Finset S × M'))) [DecidablePred (· ∈ E)] (F : DbReg X Z → Prop)
    (hE : ∀ s, s ∈ E ↔ F s.1) (c : HwRead X Z (Finset S × M')) (r : c.Result)
    (hout : ∀ D, c.Hit r D → ¬ F D) {A : QReg} (E' : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M').In (.inl (.inl (.inr c))) × E')
    (ρ : SubState (A × HwReg X Z (Finset S × M')))
    (hfree : QuerySupportedOn (fun a : A × HwReg X Z (Finset S × M') ↦ a.2.2) {b | c.Free b}
      ρ.matrix) :
    Cut.wt (((runtimeR m₀).queryStep (.inl (.inl (.inr c))) E' ℓ).post
      (Sector.ecut E ρ) r) = 0 := by
  have e : (((runtimeR m₀).queryStep (.inl (.inl (.inr c))) E' ℓ).post
      (Sector.ecut E ρ) r).matrix = 0 :=
    runtimeR_queryStep_read_conj_hwDecProj_eq_zero m₀ E F hE c r hout E' ℓ ρ.matrix hfree
  rw [Cut.wt, e, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end reads

/-! ## The registry sector and its initial weight -/

section init

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] {M : Type}

variable (M) in
/-- **The registry sector** of the hardwired register. -/
def secSet3 (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) : Set (HwReg X Z M) :=
  {s | SecEvent3 B t s.1}

instance secSet3.instDecidablePred (B : Registry X Z) (t : (Z → X) × (X → Z) × (X → Z)) :
    DecidablePred (· ∈ secSet3 M B t) :=
  fun s ↦ inferInstanceAs (Decidable (SecEvent3 B t s.1))

variable [Nonempty X] [Nonempty Z] {S : Type} [Fintype S] [DecidableEq S] [Fintype M]
  [DecidableEq M]

/-- **The initial weight of the registry sector in `runtimeR`** is uniform:
`|X|⁻¹ ^ #B.1 * (|Z|⁻¹ ^ #B.2.1 * |Z|⁻¹ ^ #B.2.2)` times the trace. -/
theorem wt_ecut_secSet3_init (m₀ : Finset S × M) (B : Registry X Z)
    (t : (Z → X) × (X → Z) × (X → Z)) {A : Type} [Fintype A] [DecidableEq A]
    (σ : Matrix A A ℂ) (ρ : SubState (A × HwReg X Z (Finset S × M)))
    (hρ : ρ.matrix = σ ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) :
    Cut.wt (Sector.ecut (secSet3 (Finset S × M) B t) ρ) = ENNReal.ofReal (σ.trace.re *
      (((Fintype.card X : ℝ)⁻¹) ^ B.1.card *
        (((Fintype.card Z : ℝ)⁻¹) ^ B.2.1.card * ((Fintype.card Z : ℝ)⁻¹) ^ B.2.2.card))) := by
  rw [Sector.wt_ecut_init m₀ _ (SecEvent3 B t) (fun _ ↦ Iff.rfl) σ ρ hρ, uniform_secEvent3]

end init

end leanSphincs.QuantumGame.StaticWave.Triple

end
