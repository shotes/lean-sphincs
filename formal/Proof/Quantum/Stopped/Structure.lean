module

public import Proof.Quantum.Qrom.TableLaw

@[expose] public section

/-!
# The structural ranked table

A scheme's honest computation, indexed by dependency rank, as a generic interface: at each
position `s` the honest computation hashes one input `cell s v`, an *adaptive address*: a function
of the values `v` at the dependencies `deps s` of `s`, all of strictly lower rank. The position is
read off the address (`addr (cell s v) = some s`, independently of `v`): **source uniqueness**. A
position is `sealed` when its input also holds secret data outside the table (a key).

* `RankedTable.toLazy`: the lazy table (`Quantum.Qrom.LazyTable`) of a ranked table; its cells are
  injective because the addresses are (`cell_injective`, `cell_inj_iff`).
* **Fixed-table agreement.** `Agrees v H`: `H` holds `v` at the cells of `v`. `tab H` is the only
  agreeing table (`agrees_iff_tab_eq`, `tab_eq_of_agrees`); two functions agreeing on the cells
  of the table of one have the same table (`tab_congr`); runtime 1 (`fill v v H`, the cells of `v`
  hardwired to `v`) agrees with `v` (`agrees_fill`) and is `H` itself when `H` agrees
  (`fill_eq_self`). `overlay v prog H` programs the cells of the positions `prog` names; justified
  programming (`Justified v prog`, every programmed value is the table's) is invisible on an
  agreeing function (`overlay_eq_self`) and keeps agreement (`agrees_overlay`).
* **The sampled table law.** `qromEvalDistMap_eq_tableAvg` (from `Quantum.Qrom.TableLaw`): a program
  against a uniform oracle observed through its table is the average over uniform values `v` of the
  program against runtime 1 with the cells of `v` hardwired. Purely combinatorially: the table of a
  uniform function is uniform (`avg_tab`), and jointly a uniform function is a uniform table `v`
  with an independent uniform function overwritten at the cells of `v` (`avg_tab_joint`).
* **Classification.** For revealed positions `R`, `Known R` is the least set containing `R` and
  every unsealed position whose dependencies are all known (`Rebuildable`). A position is
  *visible* (`s ∈ R`), *reconstructible* (not revealed but `Rebuildable`) or *secret*
  (`¬ Known R s`), exactly one of the three (`visible_or_rebuilt_or_secret`, `status_unique`).
  A cell is *hidden* (`HiddenCell`) when its input is not reconstructible: it is sealed or has a
  secret dependency (`SecretDep`, `hiddenCell_iff`; unsealed: `HiddenCell.secretDep`). A secret
  position has a hidden cell (`not_known_iff`). **Unique predecessor**: an unsealed cell with at
  most one dependency `p` is hidden exactly when `p` is a secret dependency
  (`hiddenCell_iff_of_unique`), and an addressed
  hidden cell names its secret dependencies through its address alone
  (`secretDep_of_addr`, `eq_of_addr_of_unique`).
* `close R`: the known closure as a finite set; it is closed (`known_close_iff`), monotone
  (`close_mono`) and idempotent (`close_close`).
-/

open scoped ENNReal

universe u v w

namespace leanSphincs.QuantumGame.Stopped

open Quantum Quantum.Qrom

/-- **A structural ranked table** of a random function `D → Y`: position `s` hashes the adaptive
address `cell s v`, which reads only the values at its dependencies `deps s`, of lower `rank`; the
position is read off the address; `sealed s` when the input also holds data outside the table. -/
structure RankedTable (Pos D Y : Type) where
  /-- The dependency rank of a position. -/
  rank : Pos → ℕ
  /-- The positions whose values the cell of `s` reads. -/
  deps : Pos → Finset Pos
  deps_rank : ∀ s, ∀ s' ∈ deps s, rank s' < rank s
  /-- The input hashed at position `s`, given the values `v`. -/
  cell : Pos → (Pos → Y) → D
  dep : ∀ s v v', (∀ s' ∈ deps s, v s' = v' s') → cell s v = cell s v'
  /-- The position addressed by an input, if any. -/
  addr : D → Option Pos
  addr_cell : ∀ s v, addr (cell s v) = some s
  /-- The input of `s` also holds secret data outside the table. -/
  sealed : Pos → Prop

namespace RankedTable

variable {Pos D Y : Type} (T : RankedTable Pos D Y)

/-- **Injective addresses**: equal cells, for any two value families, are at the same position. -/
theorem eq_of_cell_eq {s s' : Pos} {v v' : Pos → Y} (h : T.cell s v = T.cell s' v') : s = s' :=
  Option.some.inj ((T.addr_cell s v).symm.trans ((congrArg T.addr h).trans (T.addr_cell s' v')))

theorem cell_injective (v : Pos → Y) : Function.Injective fun s ↦ T.cell s v :=
  fun _ _ h ↦ T.eq_of_cell_eq h

theorem cell_inj_iff {s s' : Pos} {v : Pos → Y} : T.cell s v = T.cell s' v ↔ s = s' :=
  ⟨T.eq_of_cell_eq, fun h ↦ h ▸ rfl⟩

/-- The lazy table of a ranked table: `s'` precedes `s` when it is a dependency. -/
def toLazy : LazyTable Pos D Y where
  cell := T.cell
  pre s' s := s' ∈ T.deps s
  wf := Subrelation.wf (fun {a b} h ↦ T.deps_rank b a h) (measure T.rank).wf
  dep s v v' h := T.dep s v v' h
  inj := T.cell_injective

/-! ## Fixed-table agreement -/

/-- `H` holds the values `v` at the cells of `v`. -/
def Agrees (v : Pos → Y) (H : D → Y) : Prop :=
  ∀ s, H (T.cell s v) = v s

section zero

variable [Zero Y]

/-- **The table of `H`**: the honest values, by recursion on the rank. -/
noncomputable def tab (H : D → Y) : Pos → Y :=
  T.toLazy.tab H

theorem tab_eq (H : D → Y) (s : Pos) : T.tab H s = H (T.cell s (T.tab H)) :=
  T.toLazy.tab_eq H s

theorem agrees_tab (H : D → Y) : T.Agrees (T.tab H) H :=
  fun s ↦ (T.tab_eq H s).symm

/-- **The table is the only agreeing assignment.** -/
theorem tab_eq_of_agrees {v : Pos → Y} {H : D → Y} (h : T.Agrees v H) : T.tab H = v :=
  T.toLazy.tab_unique h

theorem agrees_iff_tab_eq {v : Pos → Y} {H : D → Y} : T.Agrees v H ↔ T.tab H = v :=
  ⟨T.tab_eq_of_agrees, fun h ↦ h ▸ T.agrees_tab H⟩

/-- **Fixed-table agreement.** Two functions agreeing on the cells of the table of one have the same
table. -/
theorem tab_congr {H H' : D → Y} (h : ∀ s, H' (T.cell s (T.tab H)) = H (T.cell s (T.tab H))) :
    T.tab H' = T.tab H :=
  T.tab_eq_of_agrees fun s ↦ (h s).trans (T.tab_eq H s).symm

omit [Zero Y] in
/-- Runtime 1 (the cells of `v` hardwired to `v`) agrees with `v`. -/
theorem agrees_fill (v : Pos → Y) (H : D → Y) : T.Agrees v (T.toLazy.fill v v H) :=
  T.toLazy.fill_cell v v H

theorem tab_fill (v : Pos → Y) (H : D → Y) : T.tab (T.toLazy.fill v v H) = v :=
  T.toLazy.tab_fill v H

omit [Zero Y] in
/-- Hardwiring the cells of `v` to `v` changes nothing on a function agreeing with `v`. -/
theorem fill_eq_self {v : Pos → Y} {H : D → Y} (h : T.Agrees v H) : T.toLazy.fill v v H = H :=
  T.toLazy.fill_of_cell h

omit [Zero Y] in
/-- Off the cells of `v`, runtime 1 is `H`. -/
theorem fill_of_forall_ne {v : Pos → Y} {H : D → Y} {z : D} (hz : ∀ s, T.cell s v ≠ z) :
    T.toLazy.fill v v H z = H z :=
  T.toLazy.fill_of_forall_ne hz

omit [Zero Y] in
/-- An input addressing no position is never a cell. -/
theorem cell_ne_of_addr_eq_none {z : D} (hz : T.addr z = none) (s : Pos) (v : Pos → Y) :
    T.cell s v ≠ z := by
  rintro rfl
  rw [T.addr_cell] at hz
  cases hz

omit [Zero Y] in
/-- A cell `T.cell s v` of the table, read from an addressed input, determines its position. -/
theorem eq_of_addr {z : D} {s s' : Pos} {v : Pos → Y} (hz : T.addr z = some s')
    (h : T.cell s v = z) : s = s' := by
  subst h
  rw [T.addr_cell] at hz
  exact Option.some.inj hz

omit [Zero Y] in
/-- Programmed values: every programmed value is the table's. -/
def Justified (v : Pos → Y) (prog : Pos → Option Y) : Prop :=
  ∀ s y, prog s = some y → y = v s

omit [Zero Y] in
/-- `H` with the cells of `v` at the positions `prog` names overwritten by the programmed values. -/
noncomputable def overlay (v : Pos → Y) (prog : Pos → Option Y) (H : D → Y) : D → Y :=
  T.toLazy.fill v (fun s ↦ (prog s).getD (H (T.cell s v))) H

omit [Zero Y] in
theorem overlay_cell (v : Pos → Y) (prog : Pos → Option Y) (H : D → Y) (s : Pos) :
    T.overlay v prog H (T.cell s v) = (prog s).getD (H (T.cell s v)) :=
  T.toLazy.fill_cell v _ H s

omit [Zero Y] in
theorem overlay_of_forall_ne {v : Pos → Y} (prog : Pos → Option Y) {H : D → Y} {z : D}
    (hz : ∀ s, T.cell s v ≠ z) : T.overlay v prog H z = H z :=
  T.toLazy.fill_of_forall_ne hz

omit [Zero Y] in
/-- **Justified programming is invisible** on a function agreeing with the table. -/
theorem overlay_eq_self {v : Pos → Y} {prog : Pos → Option Y} {H : D → Y}
    (hp : Justified v prog) (h : T.Agrees v H) : T.overlay v prog H = H := by
  refine T.toLazy.fill_of_cell fun s ↦ ?_
  change H (T.cell s v) = (prog s).getD (H (T.cell s v))
  cases hs : prog s with
  | none => rfl
  | some y => rw [Option.getD_some, hp s y hs, h s]

omit [Zero Y] in
/-- Justified programming keeps agreement with the table. -/
theorem agrees_overlay {v : Pos → Y} {prog : Pos → Option Y} {H : D → Y}
    (hp : Justified v prog) (h : T.Agrees v H) : T.Agrees v (T.overlay v prog H) := by
  rw [T.overlay_eq_self hp h]
  exact h

omit [Zero Y] in
/-- On runtime 1, justified programming changes nothing. -/
theorem overlay_fill {v : Pos → Y} {prog : Pos → Option Y} (hp : Justified v prog)
    (H : D → Y) : T.overlay v prog (T.toLazy.fill v v H) = T.toLazy.fill v v H :=
  T.overlay_eq_self hp (T.agrees_fill v H)

/-! ## The sampled table law -/

section law

variable [Fintype Pos] [DecidableEq Pos] [Fintype D] [DecidableEq D] [Fintype Y]

/-- **The table of a uniform function is uniform**, as weighted counts. -/
theorem card_smul_sum_tab {β : Type*} [AddCommMonoid β] (f : (Pos → Y) → β) :
    Fintype.card (D → Y) • ∑ v, f v = Fintype.card (Pos → Y) • ∑ H, f (T.tab H) := by
  have h := T.toLazy.sum_sum_fill fun v (_ : D → Y) ↦ f v
  simp only [Finset.sum_const, Finset.card_univ] at h
  rw [Finset.smul_sum]
  exact h

/-- **The joint sampled table law**: averaging over a uniform function `H` a function of `H` and its
table is averaging over a uniform table `v` and an independent uniform function `H` the same
function at `v` and runtime 1 (`H` with the cells of `v` hardwired to `v`). -/
theorem avg_tab_joint (F : (Pos → Y) → (D → Y) → ℝ≥0∞) :
    (Fintype.card (D → Y) : ℝ≥0∞)⁻¹ * ∑ H, F (T.tab H) H =
      (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (D → Y) : ℝ≥0∞)⁻¹ * ∑ v, ∑ H, F v (T.toLazy.fill v v H)) := by
  have h := T.toLazy.sum_sum_fill F
  have hP : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPt : (Fintype.card (Pos → Y) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have key : ∀ a S : ℝ≥0∞, (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ *
      (a * ((Fintype.card (Pos → Y) : ℝ≥0∞) * S)) = a * S := fun a S ↦ by
    rw [← mul_assoc, mul_comm (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ a, mul_assoc,
      ← mul_assoc (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hP hPt, one_mul]
  rw [h, nsmul_eq_mul, key]
  rfl

/-- **The sampled table law**: the table of a uniform function is uniform. -/
theorem avg_tab (f : (Pos → Y) → ℝ≥0∞) :
    (Fintype.card (D → Y) : ℝ≥0∞)⁻¹ * ∑ H, f (T.tab H) =
      (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ * ∑ v, f v := by
  have h := T.avg_tab_joint fun v _ ↦ f v
  have hD : (Fintype.card (D → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hDt : (Fintype.card (D → Y) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, ← Finset.mul_sum, ← mul_assoc (Fintype.card (D → Y) : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel hD hDt, one_mul]

end law

end zero

section qrom

variable [Fintype Pos] [DecidableEq Pos] [Fintype D] [DecidableEq D] [Fintype Y]
  [DecidableEq Y] [AddCommGroup D] [AddCommGroup Y] {L : LocalSig.{u, v}}
  {W : QReg → Type w} {A : QReg}

/-- **The sampled table law against a quantum program** (`Quantum.Qrom.qromEvalDistMap_eq_tableAvg`
for the ranked table): observed through its table, a program against a uniform random oracle has
the law of the average over uniform values `v` of the program against runtime 1 with the cells of
`v` hardwired to `v`. -/
theorem qromEvalDistMap_eq_tableAvg {M : Type} [Fintype M] [DecidableEq M] (m₀ : M)
    {β : Type*} [MeasurableSpace β] (I : L.Interp) (x : QuantumComp L (qromSpec D Y) W A)
    (ρ : SubState A) (g : (Pos → Y) → (Σ u, W u) → β) :
    qromEvalDistMap I x ρ (fun H ↦ g (T.tab H)) =
      ∑ v : Pos → Y, (Fintype.card (Pos → Y) : ℝ≥0∞)⁻¹ •
        (Sponge.spongeHardwiredReadRuntime Y D (T.toLazy.hwOf v) m₀).evalDistMap I
          (liftH x).liftOrdinary ρ (g v) :=
  Quantum.Qrom.qromEvalDistMap_eq_tableAvg T.toLazy m₀ I x ρ g

end qrom

/-! ## Visible, reconstructible and hidden -/

/-- **Known positions** for the revealed positions `R`: the revealed ones and the unsealed ones
whose dependencies are all known. -/
inductive Known (R : Set Pos) : Pos → Prop
  | revealed {s : Pos} : s ∈ R → Known R s
  | rebuilt {s : Pos} : ¬ T.sealed s → (∀ s' ∈ T.deps s, Known R s') → Known R s

/-- The input of `s` is reconstructible from the known values. -/
def Rebuildable (R : Set Pos) (s : Pos) : Prop :=
  ¬ T.sealed s ∧ ∀ s' ∈ T.deps s, T.Known R s'

/-- A secret dependency of `s`: a dependency that is not known. -/
def SecretDep (R : Set Pos) (s : Pos) : Prop :=
  ∃ s' ∈ T.deps s, ¬ T.Known R s'

/-- **A hidden cell**: the input of `s` is not reconstructible. -/
def HiddenCell (R : Set Pos) (s : Pos) : Prop :=
  ¬ T.Rebuildable R s

variable {T}

theorem known_iff {R : Set Pos} {s : Pos} : T.Known R s ↔ s ∈ R ∨ T.Rebuildable R s :=
  ⟨fun h ↦ by
    cases h with
    | revealed h => exact Or.inl h
    | rebuilt h₁ h₂ => exact Or.inr ⟨h₁, h₂⟩,
   fun h ↦ h.elim Known.revealed fun h ↦ Known.rebuilt h.1 h.2⟩

theorem Known.mono {R R' : Set Pos} (hR : R ⊆ R') {s : Pos} (h : T.Known R s) : T.Known R' s := by
  induction h with
  | revealed h => exact Known.revealed (hR h)
  | rebuilt h₁ _ ih => exact Known.rebuilt h₁ ih

theorem Rebuildable.mono {R R' : Set Pos} (hR : R ⊆ R') {s : Pos} (h : T.Rebuildable R s) :
    T.Rebuildable R' s :=
  ⟨h.1, fun s' hs' ↦ (h.2 s' hs').mono hR⟩

theorem HiddenCell.anti {R R' : Set Pos} (hR : R ⊆ R') {s : Pos} (h : T.HiddenCell R' s) :
    T.HiddenCell R s :=
  fun h' ↦ h (h'.mono hR)

/-- **The known closure is idempotent.** -/
theorem known_known_iff {R : Set Pos} {s : Pos} : T.Known {s | T.Known R s} s ↔ T.Known R s := by
  refine ⟨fun h ↦ ?_, fun h ↦ Known.revealed h⟩
  induction h with
  | revealed h => exact h
  | rebuilt h₁ _ ih => exact Known.rebuilt h₁ ih

/-- A set containing the revealed positions and closed under reconstruction contains the known
positions. -/
theorem Known.subset {R K : Set Pos} (hR : R ⊆ K)
    (hK : ∀ s, ¬ T.sealed s → (∀ s' ∈ T.deps s, s' ∈ K) → s ∈ K) {s : Pos} (h : T.Known R s) :
    s ∈ K := by
  induction h with
  | revealed h => exact hR h
  | rebuilt h₁ _ ih => exact hK _ h₁ ih

theorem hiddenCell_iff {R : Set Pos} {s : Pos} :
    T.HiddenCell R s ↔ T.sealed s ∨ T.SecretDep R s := by
  simp only [HiddenCell, Rebuildable, SecretDep, not_and_or, not_not, not_forall, exists_prop]

theorem SecretDep.hiddenCell {R : Set Pos} {s : Pos} (h : T.SecretDep R s) : T.HiddenCell R s :=
  hiddenCell_iff.mpr (Or.inr h)

/-- An unsealed hidden cell has a secret dependency. -/
theorem HiddenCell.secretDep {R : Set Pos} {s : Pos} (h : T.HiddenCell R s) (hs : ¬ T.sealed s) :
    T.SecretDep R s :=
  (hiddenCell_iff.mp h).resolve_left hs

/-- **A secret position** is unrevealed with a hidden cell. -/
theorem not_known_iff {R : Set Pos} {s : Pos} : ¬ T.Known R s ↔ s ∉ R ∧ T.HiddenCell R s := by
  rw [known_iff, not_or]
  rfl

/-- **The classification**: every position is visible, reconstructible or secret. -/
theorem visible_or_rebuilt_or_secret (R : Set Pos) (s : Pos) :
    s ∈ R ∨ (s ∉ R ∧ T.Rebuildable R s) ∨ ¬ T.Known R s := by
  by_cases hs : s ∈ R
  · exact Or.inl hs
  · by_cases hr : T.Rebuildable R s
    · exact Or.inr (Or.inl ⟨hs, hr⟩)
    · exact Or.inr (Or.inr (not_known_iff.mpr ⟨hs, hr⟩))

/-- The three classes are disjoint: a visible or reconstructible position is known. -/
theorem status_unique {R : Set Pos} {s : Pos} :
    (s ∈ R → T.Known R s) ∧ (T.Rebuildable R s → T.Known R s) :=
  ⟨Known.revealed, fun h ↦ Known.rebuilt h.1 h.2⟩

/-- A secret dependency is unrevealed. -/
theorem SecretDep.exists_notMem {R : Set Pos} {s : Pos} (h : T.SecretDep R s) :
    ∃ s' ∈ T.deps s, s' ∉ R ∧ T.HiddenCell R s' := by
  obtain ⟨s', hs', hk⟩ := h
  exact ⟨s', hs', not_known_iff.mp hk⟩

/-- **Unique predecessor.** An unsealed cell with at most the one dependency `p` is hidden exactly
when `p` is a secret dependency. -/
theorem hiddenCell_iff_of_unique {R : Set Pos} {s p : Pos} (hs : ¬ T.sealed s)
    (hp : ∀ s' ∈ T.deps s, s' = p) : T.HiddenCell R s ↔ p ∈ T.deps s ∧ ¬ T.Known R p := by
  rw [hiddenCell_iff, or_iff_right hs]
  constructor
  · rintro ⟨s', hs', hk⟩
    obtain rfl := hp s' hs'
    exact ⟨hs', hk⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨p, h₁, h₂⟩

/-- With at most one dependency, the secret dependency is that dependency. -/
theorem eq_of_unique {R : Set Pos} {s : Pos} (hu : ∀ a ∈ T.deps s, ∀ b ∈ T.deps s, a = b)
    (h : T.SecretDep R s) : ∃ p, T.deps s = {p} ∧ ¬ T.Known R p := by
  obtain ⟨p, hp, hk⟩ := h
  exact ⟨p, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun a ha ↦ hu a ha p hp⟩, hk⟩

/-- **An addressed hidden cell names its secret dependencies through its address.** If the input
`z` is the cell of a position with a secret dependency, the position is the one `z` addresses and
one of its dependencies, read off `z` alone, is secret. -/
theorem secretDep_of_addr {R : Set Pos} {z : D} {s s' : Pos} {v : Pos → Y}
    (hz : T.addr z = some s') (hc : T.cell s v = z) (h : T.SecretDep R s) :
    ∃ p ∈ T.deps s', ¬ T.Known R p := by
  obtain rfl := T.eq_of_addr hz hc
  exact h

/-- With at most one dependency at the addressed position, an addressed hidden cell identifies
**one** undisclosed predecessor, independently of the values. -/
theorem eq_of_addr_of_unique {R : Set Pos} {z : D} {s s' p : Pos} {v : Pos → Y}
    (hz : T.addr z = some s') (hc : T.cell s v = z) (hp : ∀ a ∈ T.deps s', a = p)
    (h : T.SecretDep R s) : s = s' ∧ p ∈ T.deps s' ∧ p ∉ R ∧ T.HiddenCell R p := by
  obtain rfl := T.eq_of_addr hz hc
  obtain ⟨q, hq, hk⟩ := h
  obtain rfl := hp q hq
  exact ⟨rfl, hq, not_known_iff.mp hk⟩

/-! ## The known closure as a finite set -/

section close

variable [Fintype Pos] [DecidableEq Pos]

variable (T) in
/-- The known positions as a finite set. -/
noncomputable def close (R : Set Pos) : Finset Pos :=
  @Finset.filter _ (T.Known R) (Classical.decPred _) Finset.univ

theorem mem_close {R : Set Pos} {s : Pos} : s ∈ T.close R ↔ T.Known R s := by
  unfold close
  simp

theorem subset_close (R : Finset Pos) : R ⊆ T.close ↑R :=
  fun _ hs ↦ mem_close.mpr (Known.revealed hs)

/-- The closure is closed: its known positions are its members. -/
theorem known_close_iff {R : Set Pos} {s : Pos} : T.Known ↑(T.close R) s ↔ s ∈ T.close R := by
  have h : (↑(T.close R) : Set Pos) = {s | T.Known R s} := by
    ext s
    exact mem_close
  rw [h, known_known_iff, mem_close]

theorem close_mono {R R' : Set Pos} (h : R ⊆ R') : T.close R ⊆ T.close R' :=
  fun _ hs ↦ mem_close.mpr ((mem_close.mp hs).mono h)

theorem close_close (R : Set Pos) : T.close ↑(T.close R) = T.close R := by
  ext s
  rw [mem_close, known_close_iff]

/-- A position outside the closure is secret, so not revealed. -/
theorem notMem_close {R : Set Pos} {s : Pos} (h : s ∉ T.close R) : s ∉ R ∧ T.HiddenCell R s :=
  not_known_iff.mp fun hk ↦ h (mem_close.mpr hk)

end close

end RankedTable

end leanSphincs.QuantumGame.Stopped

end
