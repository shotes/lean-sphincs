module

public import Proof.Qrom.Assembly.DeployMoves
public import Proof.Qrom.Assembly.WindowCut
public import Proof.Qrom.Assembly.Ready

@[expose] public section

/-!
# The concrete poststates of `setup`, `entry` and `install`

On the comparison runtime `oracle = runtimeR empty`, with the label `(database, hardwired cells)`
of the register (`dw`):

* `install p P (tab w) B g`, realized at `w`, moves the label by `stamp (cells g) (table)`: the
  cells of the rows of batch `g` are hardwired to their values in the structural table, their
  database contents discarded (a no-op where the database is empty, `stamp_db`); no other database
  cell and no `k`/`k'` cell changes (`install_runs`, exact on diagonal masses: `install_mass_eq`).
  The same holds for any table with the same public slot (`install_runs_of_slot`), as in the
  signer.
* Pre/post events: `install_mass_le` (any post event whose moved preimages on the support lie in a
  pre event), `install_supp` (the support law), `install_keeps` (the installed rows and agreement
  with the table, for any list of batches).
* `setup` moves the label by `stamp (cells none) (table)` (`setup_moves`, `setup_mass_le`); from the
  initial state, `entry` is supported on the empty databases with exactly the hardwired cells
  `initW`: the structural rows of batch `none`, no `k`/`k'` cell (`entry_supp`,
  `entry_installed`).
-/

namespace leanSphincs.QuantumGame.Qrom.Assembly.Deploy

open Matrix Private Stopped StaticWave GraphSigner Coordinates QuantumBridge Spec Security
  Security.GraphView Concrete _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid Staged
open scoped ENNReal Kronecker

/-! ## The stamp of a batch -/

section stamp

variable {X Z : Type} [DecidableEq Z] (zs : List Z) (t : Z → Option X)
  (c : DbReg X Z × Hw X Z)

theorem stamp_db_of_mem {z : Z} (hz : z ∈ zs) : (stamp zs t c).1.1 z = none := ite_eq_left hz

theorem stamp_db_of_notMem {z : Z} (hz : z ∉ zs) : (stamp zs t c).1.1 z = c.1.1 z :=
  ite_eq_right hz

/-- The compressed database is unchanged when it is empty on the stamped cells. -/
theorem stamp_db (h : ∀ z ∈ zs, c.1.1 z = none) : (stamp zs t c).1 = c.1 := by
  refine Prod.ext (funext fun z ↦ ?_) rfl
  by_cases hz : z ∈ zs
  · rw [stamp_db_of_mem zs t c hz, h z hz]
  · exact stamp_db_of_notMem zs t c hz

theorem stamp_hw_of_mem {z : Z} (hz : z ∈ zs) : (stamp zs t c).2.1 z = t z := ite_eq_left hz

theorem stamp_hw_of_notMem {z : Z} (hz : z ∉ zs) : (stamp zs t c).2.1 z = c.2.1 z :=
  ite_eq_right hz

/-- No `k`/`k'` cell is hardwired. -/
theorem stamp_kk : (stamp zs t c).2.2 = c.2.2 := rfl

/-- The hardwired `h` cells of `W` agree with `t`. -/
def Fits (W : Hw X Z) : Prop := ∀ z y, W.1 z = some y → t z = some y

/-- Stamping keeps the cells of `W` when they agree with `t`, and keeps the agreement. -/
theorem stamp_mono (h : Fits t c.2) {z : Z} {y : X} (hz : c.2.1 z = some y) :
    (stamp zs t c).2.1 z = some y := by
  by_cases hm : z ∈ zs
  · rw [stamp_hw_of_mem zs t c hm, h z y hz]
  · rw [stamp_hw_of_notMem zs t c hm, hz]

theorem stamp_fits (h : Fits t c.2) : Fits t (stamp zs t c).2 := fun z y hz ↦ by
  by_cases hm : z ∈ zs
  · rwa [stamp_hw_of_mem zs t c hm] at hz
  · rw [stamp_hw_of_notMem zs t c hm] at hz
    exact h z y hz

end stamp

/-! ## The batches of the private game -/

variable (p : Profile) (P : Word) (w : @World p.params)

/-- The cells of the rows of batch `g`. -/
noncomputable def cells (g : @Batch p.params) : List Address :=
  letI := p.params
  (batchRows Subtype.val g).map (cellOf P w)

/-- The structural table: the cell of each row holds the row's response. -/
noncomputable def table : Address → Option DigestResponse :=
  letI := p.params
  (tableOf P w).toLazy.tableDb (rows w) (rows w)

theorem table_cell (s : @Graph.Act p.params) :
    letI := p.params
    table p P w (cellOf P w s) = some (rows w s) := by
  let _ := p.params
  exact (tableOf P w).toLazy.tableDb_cell (rows w) (rows w) s

theorem mem_cells {g : @Batch p.params} {s : @Graph.Act p.params}
    (hs : letI := p.params; s ∈ batchRows Subtype.val g) :
    letI := p.params
    cellOf P w s ∈ cells p P w g :=
  List.mem_map_of_mem hs

/-- The rows of batch `g` are hardwired to their responses. -/
def Holds (g : @Batch p.params) (W : Hw DigestResponse Address) : Prop :=
  letI := p.params
  ∀ s ∈ batchRows Subtype.val g, W.1 (cellOf P w s) = some (rows w s)

theorem stamp_holds (g : @Batch p.params) (c : DbReg DigestResponse Address × Hw DigestResponse Address) :
    Holds p P w g (stamp (cells p P w g) (table p P w) c).2 := fun s hs ↦ by
  let _ := p.params
  rw [stamp_hw_of_mem _ _ c (mem_cells p P w hs), table_cell]

theorem stamp_holds_of_fits (g g' : @Batch p.params)
    {c : DbReg DigestResponse Address × Hw DigestResponse Address} (hf : Fits (table p P w) c.2)
    (h : Holds p P w g' c.2) : Holds p P w g' (stamp (cells p P w g) (table p P w) c).2 :=
  fun s hs ↦ stamp_mono _ _ c hf (h s hs)

/-! ## Install -/

section install

variable (m₀ : Finset (@Coord p.params) × @Selector.Memory p.params) (B : QReg)

theorem emit_runs (s : @Graph.Act p.params) :
    letI := p.params
    Runs w m₀ (emit B (par p P (tab w)) (reader p P (tab w)) s)
      (putH (cellOf P w s) (rows w s)) := by
  let _ := p.params
  have he := payload_eq p P (tab w) (rows w) s
  rw [assign_rows_tab, ← cellOf_eq_Tg p P] at he
  refine runs_next w m₀ _ (runs_next w m₀ _ ?_)
  rw [← he]
  exact runs_put w m₀ _ trivial (runs_pure w m₀ ())

/-- **The law of `install`**: it moves the label by the stamp of its batch. -/
theorem install_runs (g : @Batch p.params) :
    letI := p.params
    Runs w m₀ (install p P (tab w) B g) (stamp (cells p P w g) (table p P w)) := by
  let _ := p.params
  have h := runs_batch w m₀ _ (fun s ↦ emit_runs p P w m₀ B s) (batchRows Subtype.val g)
  have hf : (fun c ↦ (batchRows Subtype.val g).foldl
      (fun c s ↦ putH (cellOf P w s) (rows w s) c) c) = stamp (cells p P w g) (table p P w) :=
    funext fun c ↦ foldl_putH (cellOf P w) (rows w) (table p P w) (table_cell p P w) _ c
  rw [← hf]
  exact h

/-- The signer installs on a table with the same public slot. -/
theorem install_runs_of_slot {T : Table}
    (hT : letI := p.params; T Surrogates.slot = tab w Surrogates.slot) (g : @Batch p.params) :
    letI := p.params
    Runs w m₀ (install p P T B g) (stamp (cells p P w g) (table p P w)) := by
  let _ := p.params
  rw [install_congr p P (tab w) B hT]
  exact install_runs p P w m₀ B g

variable (g : @Batch p.params) (ρ : SubState (B × @Store p.params))

/-- The poststate of `install` on the oracle runtime, at its unique outcome. -/
noncomputable abbrev installPost : SubState (B × @Store p.params) :=
  letI := p.params
  (oracle.run₂ .instruments (realizeT w (install p P (tab w) B g))).post ρ ()

/-- **Exact transport of the diagonal mass** of any event of the label. -/
theorem install_mass_eq (C : Set (DbReg DigestResponse Address × Hw DigestResponse Address)) :
    diagMass {a | dw a.2 ∈ C} (installPost p P w B g ρ).matrix =
      diagMass {a | stamp (cells p P w g) (table p P w) (dw a.2) ∈ C} ρ.matrix := by
  have h := install_runs p P w (@empty p.params) B g ρ.matrix ρ.posSemidef C
  rwa [tsum_fintype, Fintype.sum_unique] at h

/-- **Pushforward of pre/post events**: if every post state with label stamped from a pre state
of the support `Sp` that lies in `B'` comes from a pre state in `Bp`, the post mass of `B'` is
at most the pre mass of `Bp`. -/
theorem install_mass_le {Sp : Set (@Store p.params)}
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) (B' Bp : Set (@Store p.params))
    (hB : ∀ s ∈ Sp, ∀ s', dw s' = stamp (cells p P w g) (table p P w) (dw s) → s' ∈ B' → s ∈ Bp) :
    diagMass (Prod.snd ⁻¹' B') (installPost p P w B g ρ).matrix ≤
      diagMass (Prod.snd ⁻¹' Bp) ρ.matrix :=
  (install_runs p P w (@empty p.params) B g).mass_le ρ.posSemidef () (Sp := Prod.snd ⁻¹' Sp) hS
    _ fun a ha q he hq ↦ hB a.2 ha q.2 he hq

/-- **The support law**: every post state has the label stamped from a state of the support. -/
theorem install_supp {Sp : Set (@Store p.params)}
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) :
    diagMass (Prod.snd ⁻¹' {s' | ∀ s ∈ Sp, dw s' ≠ stamp (cells p P w g) (table p P w) (dw s)})
      (installPost p P w B g ρ).matrix = 0 :=
  nonpos_iff_eq_zero.mp ((install_mass_le p P w B g ρ hS
    {s' | ∀ s ∈ Sp, dw s' ≠ stamp (cells p P w g) (table p P w) (dw s)} ∅
    fun s hs _ he h' ↦ h' s hs he).trans_eq (diagMass_empty' _))

/-- The invariant of the successful batches: agreement with the table, and the rows of every
installed batch hardwired. -/
def Installed (bs : List (@Batch p.params)) (s : @Store p.params) : Prop :=
  Fits (table p P w) s.2.1 ∧ ∀ g ∈ bs, Holds p P w g s.2.1

/-- **Installing a batch adds exactly its rows**: the invariant of `bs` before gives that of
`g :: bs` after. -/
theorem install_keeps (bs : List (@Batch p.params))
    (hS : diagMass (Prod.snd ⁻¹' {s | Installed p P w bs s}ᶜ) ρ.matrix = 0) :
    diagMass (Prod.snd ⁻¹' {s | Installed p P w (g :: bs) s}ᶜ)
      (installPost p P w B g ρ).matrix = 0 := by
  refine nonpos_iff_eq_zero.mp ((install_mass_le p P w B g ρ hS
    {s | Installed p P w (g :: bs) s}ᶜ ∅ fun s hs s' he h' ↦ h' ?_).trans_eq (diagMass_empty' _))
  have hw : s'.2.1 = (stamp (cells p P w g) (table p P w) (dw s)).2 := congrArg Prod.snd he
  refine ⟨?_, fun g' hg' ↦ ?_⟩
  · rw [hw]
    exact stamp_fits _ _ (dw s) hs.1
  · rw [hw]
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact stamp_holds p P w g' (dw s)
    · exact stamp_holds_of_fits p P w g g' hs.1 (hs.2 g' hg')

end install

/-! ## Setup and the entry state -/

section setup

/-- The hardwired cells after setup: the structural rows of batch `none`, no `k`/`k'` cell. -/
noncomputable def initW : Hw DigestResponse Address :=
  (fun z ↦ if z ∈ cells p P w none then table p P w z else none, Database.empty, Database.empty)

/-- The empty compressed databases. -/
def emptyDb : DbReg DigestResponse Address := (Database.empty, Database.empty, Database.empty)

theorem stamp_init :
    stamp (cells p P w none) (table p P w) (emptyDb, hwEmpty _ _) = (emptyDb, initW p P w) := by
  refine Prod.ext (stamp_db _ _ _ fun _ _ ↦ rfl) (Prod.ext (funext fun z ↦ ?_) rfl)
  by_cases hz : z ∈ cells p P w none
  · rw [stamp_hw_of_mem _ _ _ hz]
    exact (ite_eq_left hz).symm
  · rw [stamp_hw_of_notMem _ _ _ hz]
    exact (ite_eq_right hz).symm

/-- **The law of `setup`**: it moves the label by the stamp of batch `none`. -/
theorem setup_moves :
    MovesR (@empty p.params) ((@oracle p.params).run₂ .instruments (setup p P w))
      (stamp (cells p P w none) (table p P w)) := by
  let _ := p.params
  have e : setup p P w = QuantumComp₂.bind
      (realizeT w ((boundary (fun _ : Graph.Act ↦ DigestResponse)).next
        (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit)) fun _ ↦
      QuantumComp₂.bind (realizeT w (install p P (tab w) U none)) fun _ ↦
        realizeT w ((schedule p P (tab w)).initial.next
          (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit) := rfl
  have h1 : Runs w empty ((boundary (fun _ : Graph.Act ↦ DigestResponse)).next
      (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit) id :=
    runs_tick (good := fun _ ↦ True) w empty (B := U) (boundary (fun _ : Graph.Act ↦ DigestResponse))
  have h3 : Runs w empty ((schedule p P (tab w)).initial.next
      (fun _ ↦ QuantumComp₂.pure ()) : QComp (Circuit Val) U U Unit) id :=
    runs_tick (good := fun _ ↦ True) w empty (B := U) (schedule p P (tab w)).initial
  have h2 := install_runs p P w empty U none
  rw [e]
  erw [run₂_bind]
  refine Moves.bind_eq (g' := stamp (cells p P w none) (table p P w)) h1 (fun _ ↦ ?_)
    fun _ ↦ rfl
  erw [run₂_bind]
  exact Moves.bind_eq (g := stamp (cells p P w none) (table p P w)) (g' := id) h2 (fun _ ↦ h3)
    fun _ ↦ rfl

theorem setup_mass_le (ρ : SubState (U × @Store p.params)) {Sp : Set (@Store p.params)}
    (hS : diagMass (Prod.snd ⁻¹' Spᶜ) ρ.matrix = 0) (B' Bp : Set (@Store p.params))
    (hB : ∀ s ∈ Sp, ∀ s', dw s' = stamp (cells p P w none) (table p P w) (dw s) → s' ∈ B' →
      s ∈ Bp) :
    diagMass (Prod.snd ⁻¹' B') (Cut.after (@oracle p.params) (setup p P w) ρ).matrix ≤
      diagMass (Prod.snd ⁻¹' Bp) ρ.matrix :=
  (setup_moves p P w).mass_le ρ.posSemidef () (Sp := Prod.snd ⁻¹' Sp) hS _
    fun a ha q he hq ↦ hB a.2 ha q.2 he hq

/-- The initial register: empty databases, no hardwired cell. -/
theorem entry_init_supp :
    diagMass (Prod.snd ⁻¹' {s : @Store p.params | dw s = (emptyDb, hwEmpty _ _)}ᶜ)
      ((SubState.basis () : SubState U).prod (@oracle p.params).init).matrix = 0 := by
  let _ := p.params
  exact init_supp empty (SubState.basis () : SubState U)

/-- **The entry state**: supported on the empty compressed databases with exactly the hardwired
cells `initW` (the structural rows of batch `none`, no `k`/`k'` cell). -/
theorem entry_supp :
    diagMass (Prod.snd ⁻¹' {s : @Store p.params | s.1 = emptyDb ∧ s.2.1 = initW p P w}ᶜ)
      (entry p P w).matrix = 0 := by
  let _ := p.params
  refine nonpos_iff_eq_zero.mp ((setup_mass_le p P w _ (entry_init_supp p)
    {s : Store | s.1 = emptyDb ∧ s.2.1 = initW p P w}ᶜ ∅ fun s hs s' he h' ↦
    h' ?_).trans_eq (diagMass_empty' _))
  have h : dw s' = (emptyDb, initW p P w) := by
    rw [he, show dw s = (emptyDb, hwEmpty _ _) from hs, stamp_init]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem installed_initW {s : @Store p.params} (h : s.2.1 = initW p P w) :
    Installed p P w [none] s := by
  have hw : s.2.1 = (stamp (cells p P w none) (table p P w) (emptyDb, hwEmpty _ _)).2 := by
    rw [h, stamp_init]
  refine ⟨?_, fun g hg ↦ ?_⟩
  · rw [hw]
    exact stamp_fits _ _ _ fun z y hz ↦ absurd hz (by simp [hwEmpty, Database.empty])
  · rw [List.mem_singleton.mp hg, hw]
    exact stamp_holds p P w none _

/-- The entry state satisfies the installed invariant of batch `none`. -/
theorem entry_installed :
    diagMass (Prod.snd ⁻¹' {s | Installed p P w [none] s}ᶜ) (entry p P w).matrix = 0 :=
  nonpos_iff_eq_zero.mp ((diagMass_mono (S := Prod.snd ⁻¹' {s | Installed p P w [none] s}ᶜ)
    (T := Prod.snd ⁻¹' {s : @Store p.params | s.1 = emptyDb ∧ s.2.1 = initW p P w}ᶜ)
    (fun _ ha hb ↦ ha (installed_initW p P w hb.2)) _).trans_eq (entry_supp p P w))

end setup

end leanSphincs.QuantumGame.Qrom.Assembly.Deploy
