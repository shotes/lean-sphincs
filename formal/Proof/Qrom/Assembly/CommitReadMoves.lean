module

public import Proof.Qrom.Assembly.DeployMoves
public import Proof.Qrom.Assembly.TrialScan
public import Proof.Quantum.StaticWave.Sector

@[expose] public section

/-!
# Reads of a sector-fixed table: labels and determinism

The comparison runtime `runtimeR` on the cells `T` of a set of reads (the honest WOTS trials).

* **Erased labels** (`eraseL`): the label `(database, hardwired cells)` with the database cells of
  `T` erased. A read of a cell of `T` keeps the erased label (`moves_readStepE`): its Kraus
  operators change the database only at the read cell and keep the hardwired cells. Every move of
  the full label by a map commuting with the erasure is a move of the erased label
  (`Moves.map'`, `MovesR.erase`); hardwiring commutes with the erasure (`eraseL_putH`,
  `eraseL_foldl_putH`). Hence a realized read of a cell of `T` keeps the erased label (`runsE_read`).
* **The invariant** (`SecInv T h`): the operator is fixed by the sector of `h` on `T` and no cell of `T`
  is hardwired on its support. Reads, record ports, framed local instruments, returns and `bind`
  keep it (`KeepsI`).
* **Determinism** (`read_branch_eq_zero`): from an operator satisfying the invariant, a realized read
  of a cell `z ∈ T` has zero branch at every outcome other than its value at `h z`.
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

open Matrix IPFunctor Stopped StaticWave GraphSigner Deploy Trial _root_.Quantum
  _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly
open scoped ENNReal Kronecker ComplexOrder

/-! ## Coarsening a moved label -/

section map

variable {γ δ : Type} {P Q α : Type} [Fintype P] [Fintype Q]

/-- **A move of a label is a move of every image of it** by a map commuting with the moves. -/
theorem Moves.map' {labP : P → γ} {labQ : Q → γ} {d : SubInstrument P Q α} {g : γ → γ}
    (h : Moves labP labQ d g) (φ : γ → δ) {g' : δ → δ} (hφ : ∀ c, φ (g c) = g' (φ c)) :
    Moves (fun p ↦ φ (labP p)) (fun q ↦ φ (labQ q)) d g' := fun ρ hρ C ↦ by
  have e := h ρ hρ (φ ⁻¹' C)
  have hs : {p | g (labP p) ∈ φ ⁻¹' C} = {p | g' (φ (labP p)) ∈ C} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hφ]
  rw [hs] at e
  exact e

end map

/-! ## Erasing the database cells of `T` -/

section erase

variable {X Z : Type} [DecidableEq Z]

/-- The label with the database cells of `h` in `T` erased. -/
def eraseL (T : Finset Z) (c : DbReg X Z × Hw X Z) : DbReg X Z × Hw X Z :=
  ((fun z ↦ if z ∈ T then none else c.1.1 z, c.1.2), c.2)

/-- **Hardwiring commutes with the erasure.** -/
theorem eraseL_putH (T : Finset Z) (z : Z) (y : X) (c : DbReg X Z × Hw X Z) :
    eraseL T (putH z y c) = putH z y (eraseL T c) := by
  simp only [eraseL, putH]
  refine Prod.ext (Prod.ext (funext fun z' ↦ ?_) rfl) rfl
  by_cases h : z' = z
  · subst h
    simp
  · simp [Function.update_of_ne h]

theorem eraseL_foldl_putH {ι : Type} (T : Finset Z) (f : ι → Z) (y : ι → X) (l : List ι)
    (c : DbReg X Z × Hw X Z) :
    eraseL T (l.foldl (fun c i ↦ putH (f i) (y i) c) c) =
      l.foldl (fun c i ↦ putH (f i) (y i) c) (eraseL T c) := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, eraseL_putH]

end erase

/-! ## Moves of the erased label on the comparison runtime -/

section runtime

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M)

/-- `d` moves the erased label of the runtime register by `g`. -/
abbrev MovesE (T : Finset Z) {A B α : Type} [Fintype A] [Fintype B]
    (d : SubInstrument (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (B × (runtimeR (X := X) (Z := Z) m₀).D) α)
    (g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z) : Prop :=
  Moves (P := A × (runtimeR (X := X) (Z := Z) m₀).D) (Q := B × (runtimeR (X := X) (Z := Z) m₀).D)
    (fun a ↦ eraseL T (dw a.2)) (fun a ↦ eraseL T (dw a.2)) d g

/-- A move of the full label by a map commuting with the erasure moves the erased label. -/
theorem MovesR.erase {A B α : Type} [Fintype A] [Fintype B]
    {d : SubInstrument (A × (runtimeR (X := X) (Z := Z) m₀).D)
      (B × (runtimeR (X := X) (Z := Z) m₀).D) α}
    {g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z} (h : MovesR m₀ d g) (T : Finset Z)
    {g' : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z} (hg : ∀ c, eraseL T (g c) = g' (eraseL T c)) :
    MovesE m₀ T d g' :=
  Moves.map' h (eraseL T) hg

/-- **A read of a cell of `T` keeps the erased label.** -/
theorem moves_readStepE (T : Finset Z) {z : Z} (hz : z ∈ T)
    (upd : Finset S × M → Option X → Finset S × M) :
    MovesE m₀ T ((runtimeR (X := X) (Z := Z) m₀).step (.inl (.inl (.inr (.readH z upd))))) id := by
  have : Fintype ((recHwSpec X Z S M).Result (.inl (.inl (.inr (.readH z upd))))) :=
    inferInstanceAs (Fintype (Option X × (Finset S × M)))
  refine moves_conj (α := Option X × (Finset S × M)) _ (hwReadKraus (.readH z upd))
    (fun r ↦ spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r)
    (sum_readKrausH z upd) fun r q p h ↦ ?_
  obtain ⟨u', s'⟩ := q
  obtain ⟨u, s⟩ := p
  have h2 := (one_kronecker_ne_zero h).2
  unfold readKrausH at h2
  have hc := clsKraus_ne_zero_cls h2
  erw [clsKraus_apply, ite_eq_left hc] at h2
  rw [kroneckerMap_apply] at h2
  have hd := cellRead_apply_ne_zero (left_ne_zero_of_mul h2)
  have ho := right_ne_zero_of_mul h2
  have ho' : s'.1.2 = s.1.2 := by
    by_contra hne
    exact ho (Matrix.one_apply_ne hne)
  have hw : s'.2.1 = s.2.1 := by rw [hc.2]
  show eraseL T (s'.1, s'.2.1) = eraseL T (s.1, s.2.1)
  simp only [eraseL]
  refine Prod.ext (Prod.ext (funext fun x ↦ ?_) ho') hw
  by_cases hx : x ∈ T
  · simp [hx]
  · have hxz : x ≠ z := fun e ↦ hx (e ▸ hz)
    simp only [hx, ite_false]
    exact hd x hxz

variable {A : QReg}

/-- A call of a port moving a label of the runtime register moves it. -/
theorem movesL_queryStep {γ : Type} (lab : HwReg X Z (Finset S × M) → γ)
    (i : (recHwSpec X Z S M).Port) (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E) {g : γ → γ}
    (h : Moves (fun a : (recHwSpec X Z S M).In i × (runtimeR (X := X) (Z := Z) m₀).D ↦ lab a.2)
      (fun a : (recHwSpec X Z S M).Out i × (runtimeR (X := X) (Z := Z) m₀).D ↦ lab a.2)
      ((runtimeR (X := X) (Z := Z) m₀).step i) g) :
    Moves (fun a : A × (runtimeR (X := X) (Z := Z) m₀).D ↦ lab a.2)
      (fun a : QReg.of ((recHwSpec X Z S M).Out i × E) × (runtimeR (X := X) (Z := Z) m₀).D ↦
        lab a.2) ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ) g := by
  intro ρ hρ C
  have hb : ∀ r, diagMass {q : QReg.of ((recHwSpec X Z S M).Out i × E) ×
        (runtimeR (X := X) (Z := Z) m₀).D | lab q.2 ∈ C}
        (((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ).branch r ρ) =
      diagMass {x : (((recHwSpec X Z S M).Out i × (runtimeR (X := X) (Z := Z) m₀).D) × E) |
        lab x.1.2 ∈ C} ((((runtimeR (X := X) (Z := Z) m₀).step i).frame E).branch r
          ((SubInstrument.relabel (queryEquivIn ℓ (runtimeR (X := X) (Z := Z) m₀).D)).branch ()
            ρ)) := fun r ↦ by
    rw [queryStep_branch_apply]
    exact diagMass_relabel _ (fun _ ↦ rfl) _ C
  rw [tsum_congr hb, h.frame E _ ((SubInstrument.relabel _).posSemidef_branch_apply () hρ) C]
  exact diagMass_relabel _ (fun _ ↦ rfl) ρ (g ⁻¹' C)

/-- A call of a port moving the erased label moves it. -/
theorem movesE_queryStep (T : Finset Z) (i : (recHwSpec X Z S M).Port) (E : QReg)
    (ℓ : A ≃ (recHwSpec X Z S M).In i × E) {g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}
    (h : MovesE m₀ T ((runtimeR (X := X) (Z := Z) m₀).step i) g) :
    MovesE m₀ T (A := A) (B := QReg.of ((recHwSpec X Z S M).Out i × E))
      ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ) g :=
  movesL_queryStep m₀ (fun s ↦ eraseL T (dw s)) i E ℓ h

variable {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s)

/-- The realization of `x` at `v` moves the erased label by `g` on `runtimeR m₀`. -/
def RunsE (T : Finset Z) {B : QReg} {α : Type} (x : QComp (tmplSpec X Z S D M good) A B α)
    (g : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z) : Prop :=
  MovesE m₀ T ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments (realizeT v x)) g

variable {B C : QReg} {α β : Type} {g g' : DbReg X Z × Hw X Z → DbReg X Z × Hw X Z}

/-- A move of the full label by a map commuting with the erasure moves the erased label. -/
theorem runsE_of_runs {x : QComp (tmplSpec X Z S D M good) A B α} (h : Runs v m₀ x g)
    (T : Finset Z) (hg : ∀ c, eraseL T (g c) = g' (eraseL T c)) : RunsE m₀ v T x g' :=
  MovesR.erase m₀ h T hg

theorem runsE_pure (T : Finset Z) (a : α) :
    RunsE m₀ v T (QuantumComp₂.pure a : QComp (tmplSpec X Z S D M good) A A α) id :=
  runsE_of_runs m₀ v (runs_pure v m₀ a) T fun _ ↦ rfl

theorem RunsE.bind {T : Finset Z} {x : QComp (tmplSpec X Z S D M good) A B α}
    {k : α → QComp (tmplSpec X Z S D M good) B C β} (hx : RunsE m₀ v T x g)
    (hk : ∀ a, RunsE m₀ v T (k a) g') : RunsE m₀ v T (x.bind k) (g' ∘ g) := by
  unfold RunsE
  erw [realizeT_bind₂, run₂_bind]
  exact Moves.bind hx hk

/-- **A realized read of a cell of `T` keeps the erased label.** -/
theorem runsE_read (T : Finset Z) {z : Z} (hz : z ∈ T) (upd : M → Option X → M)
    (f : Option X → α) :
    RunsE m₀ v T (good := good) (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ f r.1))
      id := by
  unfold RunsE
  rw [run_read]
  exact (movesE_queryStep m₀ T _ B _ (moves_readStepE m₀ T hz _)).bind fun _ ↦
    (MovesR.erase m₀ (moves_relabel_frame m₀ _) T (g' := id) fun _ ↦ rfl).bind fun _ ↦ moves_pure _ _

end runtime

/-! ## The invariant: sector-fixed and not hardwired on `T` -/

section inv

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {M : Type} [Fintype M] [DecidableEq M]

/-- **The invariant** of the reads of `T` at the table `h`: fixed by the sector of `h` on `T`, and
no cell of `T` hardwired on the support. -/
def SecInv (T : Finset Z) (h : Z → X) {B : Type} [Fintype B] [DecidableEq B]
    (σ : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) : Prop :=
  MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ Sector.secProj M T h) σ = σ ∧
    QuerySupportedOn (fun a : B × HwReg X Z M ↦ a.2) {s | ∀ z ∈ T, s.2.1.1 z = none} σ

variable {T : Finset Z} {h : Z → X} {B : Type} [Fintype B] [DecidableEq B]

/-- A conjugation fixing every term fixes the sum. -/
theorem conj_tsum_of_fixed {N N' ι : Type} [Fintype N] [Fintype N'] (K : Matrix N' N ℂ)
    {f : ι → Matrix N N ℂ} {g : ι → Matrix N' N' ℂ} (hfix : ∀ i, MatrixMap.conj K (f i) = g i)
    (hf : Summable f ∨ ¬ Summable f ∧ ¬ Summable g) :
    MatrixMap.conj K (∑' i, f i) = ∑' i, g i := by
  rcases hf with hs | ⟨hs, hg⟩
  · have e := (LinearMap.toContinuousLinearMap (MatrixMap.conj K)).map_tsum hs
    simp only [LinearMap.coe_toContinuousLinearMap'] at e
    rw [e]
    exact tsum_congr hfix
  · rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hg, map_zero]

theorem SecInv.zero : SecInv (M := M) T h (0 : Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ) :=
  ⟨map_zero _, querySupportedOn_zero _ _⟩

theorem SecInv.tsum {ι : Type} {f : ι → Matrix (B × HwReg X Z M) (B × HwReg X Z M) ℂ}
    (hf : ∀ i, SecInv T h (f i)) : SecInv T h (∑' i, f i) := by
  refine ⟨conj_tsum_of_fixed _ (fun i ↦ (hf i).1) ?_, QuerySupportedOn.tsum fun i ↦ (hf i).2⟩
  by_cases hs : Summable f
  · exact .inl hs
  · exact .inr ⟨hs, hs⟩

/-- Every branch of `d` keeps the invariant. -/
def KeepsI (T : Finset Z) (h : Z → X) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {α : Type} (d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α) : Prop :=
  ∀ a σ, SecInv T h σ → SecInv T h (d.branch a σ)

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] {α β : Type}

theorem KeepsI.bind {d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α}
    {k : α → SubInstrument (B × HwReg X Z M) (C × HwReg X Z M) β} (hd : KeepsI T h d)
    (hk : ∀ a, KeepsI T h (k a)) : KeepsI T h (d.bind k) := fun c σ hσ ↦ by
  erw [DSubInstrument.branch_bind_apply]
  exact SecInv.tsum fun a ↦ hk a c _ (hd a σ hσ)

theorem keepsI_pure (a : α) :
    KeepsI T h (SubInstrument.pure a : SubInstrument (A × HwReg X Z M) (A × HwReg X Z M) α) :=
  fun a' σ hσ ↦ by
    by_cases ha : a' = a
    · subst ha
      rw [SubInstrument.branch_pure_self]
      exact hσ
    · rw [SubInstrument.branch_pure_of_ne ha, LinearMap.zero_apply]
      exact SecInv.zero

theorem keepsI_frame (p : SubInstrument A B α) : KeepsI T h (p.frame (HwReg X Z M)) :=
  fun a σ hσ ↦ by
    refine ⟨?_, ?_⟩
    · have e := LinearMap.congr_fun
        (MatrixMap.amplify_comp_amplifyLeft (p.branch a) (MatrixMap.conj (Sector.secProj M T h))) σ
      rw [LinearMap.comp_apply, LinearMap.comp_apply, MatrixMap.amplifyLeft_conj,
        MatrixMap.amplifyLeft_conj, hσ.1] at e
      erw [DSubInstrument.branch_frame_apply]
      exact e.symm
    · erw [DSubInstrument.branch_frame_apply]
      exact hσ.2.amplify_snd (q := fun s : HwReg X Z M ↦ s) _

theorem KeepsI.map {d : SubInstrument (A × HwReg X Z M) (B × HwReg X Z M) α} (hd : KeepsI T h d)
    (f : α → β) : KeepsI T h (d.map f) := by
  rw [SubInstrument.map_eq_bind_pure]
  exact hd.bind fun a ↦ keepsI_pure (f a)

end inv

/-! ## Calls keeping the invariant, and deterministic reads -/

section calls

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M : Type} [Fintype M] [DecidableEq M]
  (m₀ : Finset S × M) (T : Finset Z) (h : Z → X) {B E : QReg}

/-- A call whose step keeps the hardwired cells keeps the invariant, if it is off `T`. -/
theorem keepsI_queryStep (i : (recHwSpec X Z S M).Port)
    (hi : Sector.OffSector (Finset S × M) T i)
    (hstep : ∀ r (σ : Matrix (((recHwSpec X Z S M).In i) × HwReg X Z (Finset S × M))
        (((recHwSpec X Z S M).In i) × HwReg X Z (Finset S × M)) ℂ),
      QuerySupportedOn (fun a : _ × HwReg X Z (Finset S × M) ↦ a.2)
        {s : HwReg X Z (Finset S × M) | ∀ z ∈ T, s.2.1.1 z = none} σ →
      QuerySupportedOn (fun a : _ × HwReg X Z (Finset S × M) ↦ a.2)
        {s : HwReg X Z (Finset S × M) | ∀ z ∈ T, s.2.1.1 z = none}
        (((runtimeR (X := X) (Z := Z) m₀).step i).branch r σ))
    (ℓ : B ≃ (recHwSpec X Z S M).In i × E) :
    KeepsI T h ((runtimeR (X := X) (Z := Z) m₀).queryStep i E ℓ) := fun r σ hσ ↦ by
  refine ⟨?_, ?_⟩
  · have e := Sector.runtimeR_queryStep_conj_secProj m₀ T h hi E ℓ r σ
    rw [hσ.1] at e
    exact e.symm
  · exact querySupportedOn_queryStep (runtimeR (X := X) (Z := Z) m₀) (fun s ↦ s) i r
      (fun σ hσ ↦ hstep r σ hσ) E ℓ hσ.2

/-- **A read keeps the invariant**: it keeps the hardwired cells. -/
theorem keepsI_read (z : Z) (upd : Finset S × M → Option X → Finset S × M)
    (ℓ : B ≃ (recHwSpec X Z S M).In (readPort z upd) × E) :
    KeepsI T h ((runtimeR (X := X) (Z := Z) m₀).queryStep (readPort z upd) E ℓ) := by
  refine keepsI_queryStep m₀ T h (readPort z upd) trivial (fun r σ hσ ↦ ?_) ℓ
  rw [show ((runtimeR (X := X) (Z := Z) m₀).step (readPort z upd)).branch r =
    MatrixMap.conj (hwReadKraus (.readH z upd) r) from
      spongeHardwiredRuntime_step_read (hwEmpty X Z) m₀ (.readH z upd) r]
  refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
  obtain ⟨u', s'⟩ := m'
  obtain ⟨u, s⟩ := m
  have h2 := (one_kronecker_ne_zero hK).2
  unfold readKrausH at h2
  have hc := clsKraus_ne_zero_cls h2
  have hw : s'.2.1 = s.2.1 := by rw [hc.2]
  intro z' hz'
  change s'.2.1.1 z' = none
  rw [hw]
  exact hm z' hz'

/-- **A record port keeps the invariant.** -/
theorem keepsI_record (U : Finset S) (ℓ : B ≃ (recHwSpec X Z S M).In (.inr U) × E) :
    KeepsI T h ((runtimeR (X := X) (Z := Z) m₀).queryStep (.inr U) E ℓ) := by
  refine keepsI_queryStep m₀ T h (.inr U) trivial (fun r σ hσ ↦ ?_) ℓ
  rw [show ((runtimeR (X := X) (Z := Z) m₀).step (.inr U)).branch r =
    MatrixMap.conj (recKraus U r) from recStep_branch U r]
  refine QuerySupportedOn.conj hσ fun m' m hK hm ↦ ?_
  obtain ⟨-, h2⟩ := Trial.recKraus_ne_zero (X := X) (Z := Z) hK
  intro z' hz'
  rw [h2]
  exact hm z' hz'

variable {D : S → Type} [∀ s, Fintype (D s)] [∀ s, DecidableEq (D s)]
  {good : LazyProg X Z S D → Prop} (v : (s : S) → D s) {α : Type}

/-- A realized read keeps the invariant. -/
theorem keepsI_run_read (z : Z) (upd : M → Option X → M) (f : Option X → α) :
    KeepsI T h ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ f r.1)))) := by
  rw [run_read]
  exact (keepsI_read m₀ T h z _ _).bind fun _ ↦ (keepsI_frame _).bind fun _ ↦ keepsI_pure _

/-- **A read of a cell of `T` is deterministic under the invariant**: its branch at every outcome
other than the value of `h` at the cell is zero. -/
theorem read_branch_eq_zero {z : Z} (hz : z ∈ T) (upd : M → Option X → M) (f : Option X → α)
    {a : α} (ha : f (some (h z)) ≠ a)
    (ρ : Matrix (B × HwReg X Z (Finset S × M)) (B × HwReg X Z (Finset S × M)) ℂ)
    (hρ : SecInv T h ρ) :
    ((runtimeR (X := X) (Z := Z) m₀).run₂ .instruments
      (realizeT v (readLiftQ good ((readCall (.readH z upd) B).map fun r ↦ f r.1)))).branch a ρ =
      0 := by
  rw [run_read]
  erw [DSubInstrument.branch_bind_apply]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  by_cases hr : r.1 = some (h z)
  · erw [DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun u ↦ ?_).trans tsum_zero
    rw [hr, SubInstrument.branch_pure_of_ne (Ne.symm ha), LinearMap.zero_apply]
  · have hfree : QuerySupportedOn (fun a : B × HwReg X Z (Finset S × M) ↦ a.2.2.1.1 z) {none} ρ :=
      fun i j hij ↦ ⟨Set.mem_singleton_iff.mpr ((hρ.2 i j hij).1 z hz),
        Set.mem_singleton_iff.mpr ((hρ.2 i j hij).2 z hz)⟩
    have e := Sector.runtimeR_queryStep_readH_conj_secProj_eq_zero m₀ T h hz
      (fun m o ↦ (m.1, upd m.2 o)) r hr B (readIn z (fun m o ↦ (m.1, upd m.2 o)) B) ρ hfree
    rw [hρ.1] at e
    change (DSubInstrument.branch _ a) (((runtimeR (X := X) (Z := Z) m₀).queryStep
      (readPort z fun m o ↦ (m.1, upd m.2 o)) B (readIn z (fun m o ↦ (m.1, upd m.2 o)) B)).branch
        r ρ) = 0
    rw [e, map_zero]

end calls

end leanSphincs.QuantumGame.Qrom.Assembly.CommitRead

end
