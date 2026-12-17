module

public import Proof.Quantum.Stopped.Structure

@[expose] public section

/-!
# The disclosure ledger: reveal before program

The classical data runtime 2 keeps about a ranked table (`RankedTable`): the revealed positions
`rev` and the programmed values `prog`. A classical action reveals positions, programs one
position or only reads (`Action`). The **consistency rule** (`Allowed`): a position may be
programmed only once it is known from the revealed positions (`RankedTable.Known`, revealed or
reconstructible), and only with the table's value.

* `Inv T v L`: every programmed position is known and holds the table's value; it holds initially
  (`inv_empty`), is kept by every allowed action (`Inv.step`) and run (`Inv.run`).
* **Monotone closure.** Revealed positions are never forgotten (`rev_subset_step`,
  `rev_subset_run`), so the known positions and their closure only grow (`known_run`,
  `close_subset_run`), and every programmed position lies in the closure (`Inv.mem_close`).
* **Persistence.** Under the invariant, an allowed run keeps every programmed value (`prog_step`,
  `prog_run`).
* **Agreement.** Under the invariant, the programmed values are justified (`Inv.justified`), so
  programming them changes nothing on a function agreeing with the table, in particular on the real
  oracle and on runtime 1 (`Inv.overlay_eq_self`, `Inv.overlay_fill`).
-/

namespace leanSphincs.QuantumGame.Stopped

/-- **The disclosure ledger**: the revealed positions and the programmed values. -/
structure Ledger (Pos Y : Type) where
  /-- The revealed positions. -/
  rev : Finset Pos
  /-- The programmed value of each position, if any. -/
  prog : Pos → Option Y

/-- A classical action on the ledger. -/
inductive Action (Pos Y : Type) where
  /-- Reveal the positions `S`. -/
  | reveal (S : Finset Pos)
  /-- Program position `s` with the value `y`. -/
  | program (s : Pos) (y : Y)
  /-- Read without touching the ledger. -/
  | read

namespace Ledger

variable {Pos D Y : Type}

/-- The empty ledger. -/
def empty : Ledger Pos Y :=
  ⟨∅, fun _ ↦ none⟩

variable [DecidableEq Pos]

/-- One classical action. -/
def step (L : Ledger Pos Y) : Action Pos Y → Ledger Pos Y
  | .reveal S => ⟨L.rev ∪ S, L.prog⟩
  | .program s y => ⟨L.rev, Function.update L.prog s (some y)⟩
  | .read => L

/-- A run of classical actions. -/
def run (L : Ledger Pos Y) (as : List (Action Pos Y)) : Ledger Pos Y :=
  as.foldl step L

@[simp] theorem run_nil (L : Ledger Pos Y) : L.run [] = L := rfl

@[simp] theorem run_cons (L : Ledger Pos Y) (a : Action Pos Y) (as : List (Action Pos Y)) :
    L.run (a :: as) = (L.step a).run as := rfl

variable (T : RankedTable Pos D Y) (v : Pos → Y)

/-- **The consistency rule**: program only a known position, with the table's value. -/
def Allowed (L : Ledger Pos Y) : Action Pos Y → Prop
  | .reveal _ => True
  | .program s y => T.Known ↑L.rev s ∧ y = v s
  | .read => True

/-- Every action of the run is allowed when it is taken. -/
def AllowedRun : Ledger Pos Y → List (Action Pos Y) → Prop
  | _, [] => True
  | L, a :: as => Allowed T v L a ∧ AllowedRun (L.step a) as

/-- **Reveal before program**: every programmed position is known and holds the table's value. -/
def Inv (L : Ledger Pos Y) : Prop :=
  ∀ s y, L.prog s = some y → T.Known ↑L.rev s ∧ y = v s

variable {T v}

theorem inv_empty : Inv T v (empty : Ledger Pos Y) :=
  fun _ _ h ↦ nomatch h

/-- Revealed positions are never forgotten. -/
theorem rev_subset_step (L : Ledger Pos Y) (a : Action Pos Y) : L.rev ⊆ (L.step a).rev := by
  cases a with
  | reveal S => exact Finset.subset_union_left
  | program s y => exact subset_rfl
  | read => exact subset_rfl

theorem rev_subset_run (L : Ledger Pos Y) (as : List (Action Pos Y)) :
    L.rev ⊆ (L.run as).rev := by
  induction as generalizing L with
  | nil => exact subset_rfl
  | cons a as ih => exact (rev_subset_step L a).trans (ih _)

/-- **Monotone closure**: known positions stay known. -/
theorem known_run {L : Ledger Pos Y} (as : List (Action Pos Y)) {s : Pos}
    (h : T.Known ↑L.rev s) : T.Known ↑(L.run as).rev s :=
  h.mono (Finset.coe_subset.mpr (rev_subset_run L as))

theorem close_subset_run [Fintype Pos] (L : Ledger Pos Y) (as : List (Action Pos Y)) :
    T.close ↑L.rev ⊆ T.close ↑(L.run as).rev :=
  RankedTable.close_mono (Finset.coe_subset.mpr (rev_subset_run L as))

/-- The invariant is kept by an allowed action. -/
theorem Inv.step {L : Ledger Pos Y} (h : Inv T v L) {a : Action Pos Y} (ha : Allowed T v L a) :
    Inv T v (L.step a) := by
  cases a with
  | reveal S =>
    intro s y hs
    obtain ⟨h₁, h₂⟩ := h s y hs
    exact ⟨h₁.mono (Finset.coe_subset.mpr Finset.subset_union_left), h₂⟩
  | program s' y' =>
    intro s y hs
    by_cases e : s = s'
    · subst e
      change Function.update L.prog s (some y') s = some y at hs
      rw [Function.update_self, Option.some.injEq] at hs
      subst hs
      exact ha
    · change Function.update L.prog s' (some y') s = some y at hs
      rw [Function.update_of_ne e] at hs
      exact h s y hs
  | read => exact h

/-- The invariant is kept along an allowed run. -/
theorem Inv.run {L : Ledger Pos Y} (h : Inv T v L) {as : List (Action Pos Y)}
    (ha : AllowedRun T v L as) : Inv T v (L.run as) := by
  induction as generalizing L with
  | nil => exact h
  | cons a as ih => exact ih (h.step ha.1) ha.2

/-- **Persistence**: an allowed action keeps every programmed value. -/
theorem prog_step {L : Ledger Pos Y} (h : Inv T v L) {a : Action Pos Y} (ha : Allowed T v L a)
    {s : Pos} {y : Y} (hs : L.prog s = some y) : (L.step a).prog s = some y := by
  cases a with
  | reveal S => exact hs
  | program s' y' =>
    change Function.update L.prog s' (some y') s = some y
    by_cases e : s = s'
    · subst e
      rw [Function.update_self, ha.2, (h s y hs).2]
    · rw [Function.update_of_ne e]
      exact hs
  | read => exact hs

/-- **Persistence along a run.** -/
theorem prog_run {L : Ledger Pos Y} (h : Inv T v L) {as : List (Action Pos Y)}
    (ha : AllowedRun T v L as) {s : Pos} {y : Y} (hs : L.prog s = some y) :
    (L.run as).prog s = some y := by
  induction as generalizing L with
  | nil => exact hs
  | cons a as ih => exact ih (h.step ha.1) ha.2 (prog_step h ha.1 hs)

/-- Every programmed position lies in the known closure of the revealed positions. -/
theorem Inv.mem_close [Fintype Pos] {L : Ledger Pos Y} (h : Inv T v L) {s : Pos} {y : Y}
    (hs : L.prog s = some y) : s ∈ T.close ↑L.rev :=
  RankedTable.mem_close.mpr (h s y hs).1

/-- Under the invariant the programmed values are the table's. -/
theorem Inv.justified {L : Ledger Pos Y} (h : Inv T v L) : RankedTable.Justified v L.prog :=
  fun s y hs ↦ (h s y hs).2

/-- **Agreement**: programming the ledger changes nothing on a function agreeing with the table. -/
theorem Inv.overlay_eq_self {L : Ledger Pos Y} (h : Inv T v L) {H : D → Y} (hH : T.Agrees v H) :
    T.overlay v L.prog H = H :=
  T.overlay_eq_self h.justified hH

/-- On runtime 1, programming the ledger changes nothing. -/
theorem Inv.overlay_fill {L : Ledger Pos Y} (h : Inv T v L) (H : D → Y) :
    T.overlay v L.prog (T.toLazy.fill v v H) = T.toLazy.fill v v H :=
  T.overlay_fill h.justified H

end Ledger

end leanSphincs.QuantumGame.Stopped

end
