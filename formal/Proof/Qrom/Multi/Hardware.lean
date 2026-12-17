module

public import Proof.Qrom.Multi.Owner
public import Proof.Qrom.Assembly.ReserveBook

@[expose] public section

/-!
# Global hardware support for all users on one register

All users share one hardwired register. Its `h` cells must fit the disjoint union of the users'
structural tables (`hwTableₙ`), hold every batch issued at each user (including the setup batch
`none`), and be empty outside the union of the installed rows (`installedₙ`). This is
`Hardwareₙ`; the old `Staged.Hardware` (in particular its `off` field) is *not* true of the full
register for one user.

* `ownHw A u W` restricts the `h` cells to the addresses owned by `u` (`owner A z = some u`).
* **Consistency per owner** (`hardwareₙ_iff`): `Hardwareₙ` holds iff every owned restriction
  satisfies the local `Staged.Hardware` and no unowned cell is hardwired. In particular the local
  projected `fits`/`on`/`off` (`hardware_ownHw`).
* **Stamp laws**: a user's local table and the global table agree on the user's cells, so the
  local stamp of a batch is the global one (`stamp_hwTableₙ`). A stamp at `u` leaves every foreign
  restriction (`ownHw_stamp_of_ne`) and every foreign database cell (`stamp_db_of_owner_ne`)
  unchanged, and acts on `u`'s restriction as the local stamp (`ownHw_stamp_self`).
* **Preservation** (`hardwareₙ_stamp`, `hardwareₙ_page`): stamping the batch newly issued at `u`
  keeps the invariant with the journal of `u` advanced and all others fixed. A stamp may discard
  a previous compressed cell and install a hardwired one; no earlier adversary hit is assumed.
* **Start** (`hardwareₙ_start`): after every user's setup the register is `initWₙ`, the union of
  the local setup cells, whose owned restrictions are the local `Deploy.initW`
  (`ownHw_initWₙ`); it is also the fold of the per-user setup stamps from the empty register
  (`stampSetups_eq`).
-/

namespace leanSphincs.QuantumGame.Multi.Shared

open Private Stopped StaticWave GraphSigner QuantumBridge Spec Security Security.GraphView Concrete
  _root_.Quantum _root_.Quantum.Qrom _root_.Quantum.Sponge Qrom.Graph Qrom.Assembly
  Qrom.Assembly.Coordinates Qrom.Assembly.Staged Qrom.Assembly.Deploy

variable {n : ℕ}

/-! ## Owned restriction of the hardware -/

section own

variable (A : Fin n → Word) (u : Fin n)

/-- The hardwired `h` cells owned by `u`; the `k`/`k'` cells are kept. -/
noncomputable def ownHw (W : Hw DigestResponse Address) : Hw DigestResponse Address :=
  (fun z ↦ if owner A z = some u then W.1 z else none, W.2)

variable {A u}

theorem ownHw_of_owner {W : Hw DigestResponse Address} {z : Address} (h : owner A z = some u) :
    (ownHw A u W).1 z = W.1 z := ite_eq_left h

theorem ownHw_of_not_owner {W : Hw DigestResponse Address} {z : Address}
    (h : owner A z ≠ some u) : (ownHw A u W).1 z = none := ite_eq_right h

theorem ownHw_snd (W : Hw DigestResponse Address) : (ownHw A u W).2 = W.2 := rfl

theorem owner_of_ownHw {W : Hw DigestResponse Address} {z : Address} {y : DigestResponse}
    (h : (ownHw A u W).1 z = some y) : owner A z = some u ∧ W.1 z = some y := by
  by_cases ho : owner A z = some u
  · exact ⟨ho, by rwa [ownHw_of_owner ho] at h⟩
  · rw [ownHw_of_not_owner ho] at h
    cases h

end own

/-! ## The global structural table -/

variable (p : Profile) (A : Fin n → Word) (w : Fin n → @Staged.World p.params)

/-- **The global structural table**: the table of the owner. -/
noncomputable def hwTableₙ (z : Address) : Option DigestResponse :=
  (owner A z).bind fun u ↦ table p (A u) (w u) z

variable {p A w}

theorem hwTableₙ_of_owner {z : Address} {u : Fin n} (h : owner A z = some u) :
    hwTableₙ p A w z = table p (A u) (w u) z := by
  rw [hwTableₙ, h, Option.bind_some]

theorem owner_of_table (hA : Function.Injective A) {u : Fin n} {z : Address} {y : DigestResponse}
    (h : table p (A u) (w u) z = some y) : owner A z = some u := by
  let _ := p.params
  by_contra ho
  have hz : ∀ s, (tableOf (A u) (w u)).toLazy.cell s (rows (w u)) ≠ z := fun s hs ↦
    ho (hs ▸ owner_cellOf p hA u (w u) s)
  rw [Deploy.table, LazyTable.tableDb_of_forall_ne _ hz] at h
  cases h

/-- Off its owner, a user's table is empty. -/
theorem table_of_owner_ne (hA : Function.Injective A) {u : Fin n} {z : Address}
    (h : owner A z ≠ some u) : table p (A u) (w u) z = none := by
  cases ht : table p (A u) (w u) z with
  | none => rfl
  | some y => exact absurd (owner_of_table hA ht) h

theorem owner_of_mem_cells (hA : Function.Injective A) {u : Fin n} {g : @Batch p.params}
    {z : Address} (hz : z ∈ cells p (A u) (w u) g) : owner A z = some u := by
  let _ := p.params
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hz
  exact owner_cellOf p hA u (w u) s

theorem owner_of_installed (hA : Function.Injective A) {u : Fin n} {j : @Journal p.params}
    {z : Address} (hz : installed p (A u) (w u) j z) : owner A z = some u := by
  obtain ⟨t, rfl⟩ := installed_cell p (A u) (w u) j hz
  exact owner_cellOf p hA u (w u) t

/-- **The combined stamp equation**: on a user's cells the local and global tables agree. -/
theorem stamp_hwTableₙ (hA : Function.Injective A) (u : Fin n) (g : @Batch p.params)
    (c : DbReg DigestResponse Address × Hw DigestResponse Address) :
    stamp (cells p (A u) (w u) g) (table p (A u) (w u)) c =
      stamp (cells p (A u) (w u) g) (hwTableₙ p A w) c := by
  refine Prod.ext rfl (Prod.ext (funext fun z ↦ ?_) rfl)
  by_cases hz : z ∈ cells p (A u) (w u) g
  · rw [stamp_hw_of_mem _ _ _ hz, stamp_hw_of_mem _ _ _ hz,
      hwTableₙ_of_owner (owner_of_mem_cells hA hz)]
  · rw [stamp_hw_of_notMem _ _ _ hz, stamp_hw_of_notMem _ _ _ hz]

/-! ## Stamp laws -/

section stamp

variable (hA : Function.Injective A) {u : Fin n} (g : @Batch p.params) (t : Address → Option DigestResponse)
  (c : DbReg DigestResponse Address × Hw DigestResponse Address)
include hA

theorem notMem_cells_of_owner_ne {z : Address} (hz : owner A z ≠ some u) :
    z ∉ cells p (A u) (w u) g := fun hm ↦ hz (owner_of_mem_cells hA hm)

/-- A stamp at `u` keeps every database cell not owned by `u`. -/
theorem stamp_db_of_owner_ne {z : Address} (hz : owner A z ≠ some u) :
    (stamp (cells p (A u) (w u) g) t c).1.1 z = c.1.1 z :=
  stamp_db_of_notMem _ _ c (notMem_cells_of_owner_ne hA g hz)

/-- A stamp at `u` keeps every hardwired cell not owned by `u`. -/
theorem stamp_hw_of_owner_ne {z : Address} (hz : owner A z ≠ some u) :
    (stamp (cells p (A u) (w u) g) t c).2.1 z = c.2.1 z :=
  stamp_hw_of_notMem _ _ c (notMem_cells_of_owner_ne hA g hz)

/-- **A stamp at `u` leaves every foreign restriction unchanged.** -/
theorem ownHw_stamp_of_ne {v : Fin n} (hv : v ≠ u) :
    ownHw A v (stamp (cells p (A u) (w u) g) t c).2 = ownHw A v c.2 := by
  refine Prod.ext (funext fun z ↦ ?_) rfl
  by_cases ho : owner A z = some v
  · rw [ownHw_of_owner ho, ownHw_of_owner ho,
      stamp_hw_of_owner_ne hA g t c (fun h ↦ hv (Option.some_injective _ (ho.symm.trans h)))]
  · rw [ownHw_of_not_owner ho, ownHw_of_not_owner ho]

/-- **On its own restriction a stamp at `u` is the local stamp.** -/
theorem ownHw_stamp_self :
    ownHw A u (stamp (cells p (A u) (w u) g) t c).2 =
      (stamp (cells p (A u) (w u) g) t (c.1, ownHw A u c.2)).2 := by
  refine Prod.ext (funext fun z ↦ ?_) rfl
  by_cases ho : owner A z = some u
  · rw [ownHw_of_owner ho]
    by_cases hz : z ∈ cells p (A u) (w u) g
    · rw [stamp_hw_of_mem _ _ _ hz, stamp_hw_of_mem _ _ _ hz]
    · rw [stamp_hw_of_notMem _ _ _ hz, stamp_hw_of_notMem _ _ _ hz, ownHw_of_owner ho]
  · rw [ownHw_of_not_owner ho, stamp_hw_of_notMem _ _ _ (notMem_cells_of_owner_ne hA g ho),
      ownHw_of_not_owner ho]

end stamp

/-! ## The global invariant -/

variable (p A w) (j : Fin n → @Journal p.params)

/-- The union of the installed rows of all users. -/
def installedₙ (z : Address) : Prop := ∃ u, installed p (A u) (w u) (j u) z

/-- **Global hardware support**: the hardwired cells fit the union of the tables, hold every
batch issued at each user, and are empty off the union of the installed rows. -/
structure Hardwareₙ (W : Hw DigestResponse Address) : Prop where
  fits : Fits (hwTableₙ p A w) W
  on : ∀ u, ∀ g ∈ (@Journal.batches p.params (j u)), Holds p (A u) (w u) g W
  off : ∀ z, ¬installedₙ p A w j z → W.1 z = none

variable {p A w j}

theorem installedₙ_iff (hA : Function.Injective A) {u : Fin n} {z : Address}
    (ho : owner A z = some u) : installedₙ p A w j z ↔ installed p (A u) (w u) (j u) z := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun h ↦ ⟨u, h⟩⟩
  obtain rfl : v = u := Option.some_injective _ ((owner_of_installed hA hv).symm.trans ho)
  exact hv

theorem not_installedₙ_of_owner_none (hA : Function.Injective A) {z : Address}
    (ho : owner A z = none) : ¬installedₙ p A w j z := fun ⟨_, hv⟩ ↦ by
  rw [owner_of_installed hA hv] at ho
  cases ho

theorem Hardwareₙ.owner_none (hA : Function.Injective A) {W : Hw DigestResponse Address}
    (h : Hardwareₙ p A w j W) {z : Address} (ho : owner A z = none) : W.1 z = none :=
  h.off z (not_installedₙ_of_owner_none hA ho)

/-- Holding a batch of `u` only reads `u`'s cells. -/
theorem holds_ownHw_iff (hA : Function.Injective A) (u : Fin n) (g : @Batch p.params)
    (W : Hw DigestResponse Address) :
    Holds p (A u) (w u) g (ownHw A u W) ↔ Holds p (A u) (w u) g W := by
  let _ := p.params
  refine forall₂_congr fun s _ ↦ ?_
  rw [ownHw_of_owner (owner_cellOf p hA u (w u) s)]

/-- **The local projected hardware**: the owned restriction satisfies the local invariant
(`fits`, `on` and `off`). -/
theorem hardware_ownHw (hA : Function.Injective A) {W : Hw DigestResponse Address}
    (h : Hardwareₙ p A w j W) (u : Fin n) : Hardware p (A u) (w u) (j u) (ownHw A u W) where
  fits z y hy := by
    obtain ⟨ho, hw⟩ := owner_of_ownHw hy
    rw [← hwTableₙ_of_owner ho]
    exact h.fits z y hw
  on g hg := (holds_ownHw_iff hA u g W).mpr (h.on u g hg)
  off z hz := by
    by_cases ho : owner A z = some u
    · rw [ownHw_of_owner ho]
      exact h.off z fun hi ↦ hz ((installedₙ_iff hA ho).mp hi)
    · exact ownHw_of_not_owner ho

/-- **Consistency per owner**: the global invariant is the conjunction of the local invariants of
the owned restrictions and the absence of unowned hardwired cells. -/
theorem hardwareₙ_iff (hA : Function.Injective A) (W : Hw DigestResponse Address) :
    Hardwareₙ p A w j W ↔
      (∀ u, Hardware p (A u) (w u) (j u) (ownHw A u W)) ∧ ∀ z, owner A z = none → W.1 z = none := by
  refine ⟨fun h ↦ ⟨hardware_ownHw hA h, fun z ↦ h.owner_none hA⟩, fun ⟨hl, hn⟩ ↦ ?_⟩
  refine ⟨fun z y hy ↦ ?_, fun u g hg ↦ (holds_ownHw_iff hA u g W).mp ((hl u).on g hg),
    fun z hz ↦ ?_⟩
  · cases ho : owner A z with
    | none => rw [hn z ho] at hy; cases hy
    | some u =>
      rw [hwTableₙ_of_owner ho]
      exact (hl u).fits z y (by rwa [ownHw_of_owner ho])
  · cases ho : owner A z with
    | none => exact hn z ho
    | some u =>
      rw [← ownHw_of_owner (W := W) ho]
      exact (hl u).off z fun hi ↦ hz ⟨u, hi⟩

/-- **No trial cell of any user is hardwired.** -/
theorem hardwareₙ_no_trial (hA : Function.Injective A) {W : Hw DigestResponse Address}
    (h : Hardwareₙ p A w j W) (v : Fin n) : ∀ z ∈ trialSet p (A v) (w v), W.1 z = none := by
  let _ := p.params
  intro z hz
  rw [← ownHw_of_owner (W := W) (owner_trialSet p hA v (w v) hz)]
  refine (hardware_ownHw hA h v).off z fun hi ↦ ?_
  obtain ⟨t, rfl⟩ := installed_cell p (A v) (w v) (j v) hi
  exact Option.some_ne_none t ((posOf_cellOf (A v) (w v) t).symm.trans
    (Commit.posOf_of_mem_trialAddrs (parameter p (A v) (w v)) (trialData p (A v) (w v)) hz))

/-! ## Preservation -/

theorem holds_stamp_mono {zs : List Address} {c : DbReg DigestResponse Address × Hw DigestResponse Address}
    (hf : Fits (hwTableₙ p A w) c.2) {v : Fin n} {b : @Batch p.params}
    (h : Holds p (A v) (w v) b c.2) : Holds p (A v) (w v) b (stamp zs (hwTableₙ p A w) c).2 :=
  fun s hs ↦ stamp_mono _ _ c hf (h s hs)

theorem holds_stamp_new (hA : Function.Injective A) (u : Fin n) (g : @Batch p.params)
    (c : DbReg DigestResponse Address × Hw DigestResponse Address) :
    Holds p (A u) (w u) g (stamp (cells p (A u) (w u) g) (hwTableₙ p A w) c).2 := by
  rw [← stamp_hwTableₙ hA]
  exact stamp_holds p (A u) (w u) g c

theorem installed_of_mem_cells {u : Fin n} {g : @Batch p.params} {j₀ : @Journal p.params}
    (hg : g ∈ (@Journal.batches p.params j₀)) {z : Address} (hz : z ∈ cells p (A u) (w u) g) :
    installed p (A u) (w u) j₀ z := by
  let _ := p.params
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
  exact ⟨g, hg, s, mem_batchRows.mp hs, rfl⟩

/-- **Stamping a newly issued batch at `u`** keeps the global invariant, with the batches of `u`
advanced by `g` and every other user's batches unchanged. The stamp may discard compressed cells:
no earlier adversary hit is excluded. -/
theorem hardwareₙ_stamp (hA : Function.Injective A) {j' : Fin n → @Journal p.params} (u : Fin n)
    (g : @Batch p.params)
    {c : DbReg DigestResponse Address × Hw DigestResponse Address} (hh : Hardwareₙ p A w j c.2)
    (hu : ∀ b, b ∈ (@Journal.batches p.params (j' u)) ↔ b = g ∨ b ∈ (@Journal.batches p.params (j u)))
    (hv : ∀ v ≠ u, ∀ b, b ∈ (@Journal.batches p.params (j' v)) ↔ b ∈ (@Journal.batches p.params (j v))) :
    Hardwareₙ p A w j' (stamp (cells p (A u) (w u) g) (table p (A u) (w u)) c).2 := by
  rw [stamp_hwTableₙ hA]
  refine ⟨stamp_fits _ _ c hh.fits, fun v b hb ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hvu : v = u
    · subst hvu
      rcases (hu b).mp hb with rfl | hb
      · exact holds_stamp_new hA v b c
      · exact holds_stamp_mono hh.fits (hh.on v b hb)
    · exact holds_stamp_mono hh.fits (hh.on v b ((hv v hvu b).mp hb))
  · have hn : z ∉ cells p (A u) (w u) g := fun hm ↦
      hz ⟨u, installed_of_mem_cells ((hu g).mpr (.inl rfl)) hm⟩
    rw [stamp_hw_of_notMem _ _ _ hn]
    refine hh.off z fun ⟨v, b, hb, t, ht, he⟩ ↦ hz ⟨v, b, ?_, t, ht, he⟩
    by_cases hvu : v = u
    · subst hvu
      exact (hu b).mpr (.inr hb)
    · exact (hv v hvu b).mpr hb

/-- **A page at `u`**: push the page onto `u`'s journal, others unchanged. -/
theorem hardwareₙ_page (hA : Function.Injective A) (u : Fin n) (r : @Page p.params)
    {c : DbReg DigestResponse Address × Hw DigestResponse Address} (hh : Hardwareₙ p A w j c.2) :
    Hardwareₙ p A w (Function.update j u (@Journal.push p.params (j u) r))
      (stamp (cells p (A u) (w u) (@Page.batch p.params r)) (table p (A u) (w u)) c).2 :=
  hardwareₙ_stamp hA u (@Page.batch p.params r) hh (fun b ↦ by
      let _ := p.params
      rw [Function.update_self, Journal.batches_push, List.mem_cons])
    fun v hv b ↦ by rw [Function.update_of_ne hv]

/-- The label form: if the label moves by the stamp of `u`'s new batch, the invariant moves. -/
theorem hardwareₙ_moved (hA : Function.Injective A) {j' : Fin n → @Journal p.params} (u : Fin n)
    (g : @Batch p.params) {S M : Type} {s s' : HwReg DigestResponse Address (Finset S × M)}
    (hh : Hardwareₙ p A w j s.2.1)
    (hu : ∀ b, b ∈ (@Journal.batches p.params (j' u)) ↔ b = g ∨ b ∈ (@Journal.batches p.params (j u)))
    (hv : ∀ v ≠ u, ∀ b, b ∈ (@Journal.batches p.params (j' v)) ↔ b ∈ (@Journal.batches p.params (j v)))
    (he : dw s' = stamp (cells p (A u) (w u) g) (table p (A u) (w u)) (dw s)) :
    Hardwareₙ p A w j' s'.2.1 := by
  rw [show s'.2.1 = _ from congrArg Prod.snd he]
  exact hardwareₙ_stamp hA u g hh hu hv

/-! ## The start -/

variable (p A w)

/-- **The hardware after every user's setup**: the union of the local setup cells. -/
noncomputable def initWₙ : Hw DigestResponse Address :=
  (fun z ↦ (owner A z).bind fun u ↦ (initW p (A u) (w u)).1 z, Database.empty, Database.empty)

variable {p A w}

theorem initW_of_owner_ne (hA : Function.Injective A) {u : Fin n} {z : Address}
    (h : owner A z ≠ some u) : (initW p (A u) (w u)).1 z = none := by
  classical
  change (if z ∈ cells p (A u) (w u) none then table p (A u) (w u) z else none) = none
  rw [ite_eq_right (notMem_cells_of_owner_ne hA none h)]

/-- **The owned restriction of the start is the local setup hardware.** -/
theorem ownHw_initWₙ (hA : Function.Injective A) (u : Fin n) :
    ownHw A u (initWₙ p A w) = initW p (A u) (w u) := by
  refine Prod.ext (funext fun z ↦ ?_) rfl
  by_cases ho : owner A z = some u
  · rw [ownHw_of_owner ho]
    change (owner A z).bind _ = _
    rw [ho, Option.bind_some]
  · rw [ownHw_of_not_owner ho, initW_of_owner_ne hA ho]

/-- **The start**: after the setups the invariant holds for the empty journals. -/
theorem hardwareₙ_start (hA : Function.Injective A) :
    Hardwareₙ p A w (fun _ ↦ @Journal.start p.params) (initWₙ p A w) := by
  refine (hardwareₙ_iff hA _).mpr ⟨fun u ↦ ?_, fun z ho ↦ ?_⟩
  · rw [ownHw_initWₙ hA u]
    exact hardware_start p (A u) (w u)
  · change (owner A z).bind _ = none
    rw [ho, Option.bind_none]

/-- The composite of the users' setup stamps, in list order. -/
noncomputable def stampSetups (l : List (Fin n)) (c : DbReg DigestResponse Address × Hw DigestResponse Address) :
    DbReg DigestResponse Address × Hw DigestResponse Address :=
  l.foldl (fun c u ↦ stamp (cells p (A u) (w u) none) (table p (A u) (w u)) c) c

theorem stampSetups_db (l : List (Fin n))
    (c : DbReg DigestResponse Address × Hw DigestResponse Address)
    (h : ∀ u ∈ l, ∀ z ∈ cells p (A u) (w u) none, c.1.1 z = none) :
    (stampSetups (p := p) (A := A) (w := w) l c).1 = c.1 := by
  induction l generalizing c with
  | nil => rfl
  | cons u l ih =>
    simp only [stampSetups, List.foldl_cons] at ih ⊢
    have h1 := stamp_db (cells p (A u) (w u) none) (table p (A u) (w u)) c
      (h u (List.mem_cons_self))
    rw [ih _ fun v hv z hz ↦ by rw [h1]; exact h v (List.mem_cons_of_mem _ hv) z hz, h1]

theorem stampSetups_hw (hA : Function.Injective A) (l : List (Fin n))
    (c : DbReg DigestResponse Address × Hw DigestResponse Address) (z : Address) :
    (stampSetups (p := p) (A := A) (w := w) l c).2.1 z =
      if ∃ u ∈ l, z ∈ cells p (A u) (w u) none then hwTableₙ p A w z else c.2.1 z := by
  classical
  induction l generalizing c with
  | nil => simp [stampSetups]
  | cons u l ih =>
    simp only [stampSetups, List.foldl_cons] at ih ⊢
    rw [ih, stamp_hwTableₙ hA]
    by_cases he : ∃ v ∈ l, z ∈ cells p (A v) (w v) none
    · obtain ⟨v, hv, hzv⟩ := he
      rw [ite_eq_left ⟨v, hv, hzv⟩, ite_eq_left ⟨v, List.mem_cons_of_mem _ hv, hzv⟩]
    · rw [ite_eq_right he]
      by_cases hz : z ∈ cells p (A u) (w u) none
      · rw [stamp_hw_of_mem _ _ _ hz, ite_eq_left ⟨u, List.mem_cons_self, hz⟩]
      · rw [stamp_hw_of_notMem _ _ _ hz, ite_eq_right]
        rintro ⟨v, hv, hzv⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hz hzv
        · exact he ⟨v, hv, hzv⟩

theorem stampSetups_kk (l : List (Fin n)) (c : DbReg DigestResponse Address × Hw DigestResponse Address) :
    (stampSetups (p := p) (A := A) (w := w) l c).2.2 = c.2.2 := by
  induction l generalizing c with
  | nil => rfl
  | cons u l ih => exact ih _

/-- **The setups of all users**, in any order containing every user, take the empty register to
the empty databases with hardware `initWₙ`. -/
theorem stampSetups_eq (hA : Function.Injective A) {l : List (Fin n)} (hl : ∀ u, u ∈ l) :
    stampSetups (p := p) (A := A) (w := w) l (emptyDb, hwEmpty _ _) = (emptyDb, initWₙ p A w) := by
  classical
  refine Prod.ext (stampSetups_db l _ fun _ _ _ _ ↦ rfl)
    (Prod.ext (funext fun z ↦ ?_) (stampSetups_kk l _))
  rw [stampSetups_hw hA]
  change _ = (owner A z).bind _
  cases ho : owner A z with
  | none =>
    rw [Option.bind_none, ite_eq_right]
    · rfl
    rintro ⟨u, -, hz⟩
    rw [owner_of_mem_cells hA hz] at ho
    cases ho
  | some u =>
    rw [Option.bind_some, hwTableₙ_of_owner ho]
    change _ = if z ∈ cells p (A u) (w u) none then table p (A u) (w u) z else none
    by_cases hz : z ∈ cells p (A u) (w u) none
    · rw [ite_eq_left ⟨u, hl u, hz⟩, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right]
      · rfl
      rintro ⟨v, -, hv⟩
      obtain rfl : v = u := Option.some_injective _ ((owner_of_mem_cells hA hv).symm.trans ho)
      exact hz hv

end leanSphincs.QuantumGame.Multi.Shared

end
