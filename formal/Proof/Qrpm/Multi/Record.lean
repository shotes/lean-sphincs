module

public import Proof.Qrpm.Assembly.PathSupport
public import Proof.Qrpm.Multi.Coordinates

@[expose] public section

/-!
# The global record set, projected to each user

All users share one hardware memory and one record set `Finset (Coord n)`. User `i` sees the
ledger `projBook i d`: the **whole** shared hardware, and the preimage of the record set under
`tagAt i` (its own rounds and words, and the shared key coordinates).

* `projBook_record`: recording a tagged set of user `i` is recording the local set in user `i`'s
  projection; `projBook_record_ne`: a record of user `j ≠ i` adds only key coordinates to the
  projection of `i`; `projBook_prog`: a program port acts on the shared hardware alike.
* `guarded_transport`, `witnessed_transport`: the scalar invariants survive any hardware growth
  (`HwKept`: a row installed by anyone stays present) and any record change that adds no
  private coordinate of the user. Key records are irrelevant to both.
* `Guardedₙ`, `Witnessedₙ`: every user's scalar invariant on its projection. `Guardedₙ.step`:
  a step of user `j` keeps the global invariant as soon as it keeps `j`'s own, the hardware only
  grows and the record only gains `j`-tagged coordinates. `Guardedₙ.foreign`: other users'
  steps are free.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.StaticWave.Support
  _root_.leanSphincs.QuantumBridge _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

variable [Params] {n : ℕ}

/-- User `i`'s coordinates as an embedding. -/
def tagEmb (i : Fin n) : Paths.Joint.Coord ↪ Coord n := ⟨tagAt i, tagAt_injective i⟩

/-- A local coordinate that is not one of the shared keys. -/
def NonKey (s : Paths.Joint.Coord) : Prop := ∀ x, s ≠ .inl (.inr x)

/-- **User `i`'s ledger**: the shared hardware and the user's preimage of the record set. -/
noncomputable def projBook (i : Fin n) (d : Book X Z (Coord n)) : Ledger :=
  (d.1, d.2.preimage (tagAt i) (tagAt_injective i).injOn)

theorem mem_projBook {i : Fin n} {d : Book X Z (Coord n)} {s : Paths.Joint.Coord} :
    s ∈ (projBook i d).2 ↔ tagAt i s ∈ d.2 :=
  Finset.mem_preimage (hf := (tagAt_injective i).injOn)

theorem projBook_hw (i : Fin n) (d : Book X Z (Coord n)) : (projBook i d).1 = d.1 := rfl

/-- **Own record**: a tagged record of user `i` is the local record in its projection. -/
theorem projBook_record (i : Fin n) (d : Book X Z (Coord n)) (T : Finset Paths.Joint.Coord) :
    projBook i (d.1, d.2 ∪ T.map (tagEmb i)) = ((projBook i d).1, (projBook i d).2 ∪ T) := by
  refine Prod.ext rfl (Finset.ext fun s ↦ ?_)
  simp only [mem_projBook, Finset.mem_union, Finset.mem_map, tagEmb,
    Function.Embedding.coeFn_mk, (tagAt_injective i).eq_iff, exists_eq_right]

/-- **Foreign record**: a record of user `j ≠ i` adds no private coordinate of user `i`. -/
theorem projBook_record_ne {i j : Fin n} (h : j ≠ i) (d : Book X Z (Coord n))
    (T : Finset Paths.Joint.Coord) {s : Paths.Joint.Coord} (hs : NonKey s) :
    s ∈ (projBook i (d.1, d.2 ∪ T.map (tagEmb j))).2 ↔ s ∈ (projBook i d).2 := by
  simp only [mem_projBook, Finset.mem_union, Finset.mem_map, tagEmb, Function.Embedding.coeFn_mk,
    or_iff_left_iff_imp]
  rintro ⟨t, -, ht⟩
  exact absurd ht.symm (tagAt_ne h.symm hs)

/-- A program port acts on the shared hardware of every projection alike. -/
theorem projBook_prog {M : Type} (i : Fin n) (d : Book X Z (Coord n)) (c : HwProg X Z) :
    projBook i (advance (M := M) d (.inl (.inr c))) =
      advance (M := M) (projBook i d) (.inl (.inr c)) := rfl

/-- A tagged record port of user `i` is the local record port in its projection. -/
theorem projBook_advance_record {M : Type} (i : Fin n) (d : Book X Z (Coord n))
    (T : Finset Paths.Joint.Coord) :
    projBook i (advance (M := M) d (.inr (T.map (tagEmb i)))) =
      advance (M := M) (projBook i d) (.inr T) :=
  projBook_record i d T

section transport

variable (π : Equiv.Perm (X × Z)) (mat : Paths.Mat) (y : Paths.Round → X) (f : JointKey)
  (hsb : shakeBytes = 20480)

/-- The private coordinates recorded in `e` were recorded in `d`. -/
def PrivKept (d e : Ledger) : Prop := ∀ s, NonKey s → s ∈ e.2 → s ∈ d.2

theorem lone_transport {d e : Ledger} (he : PrivKept d e) {r : Paths.Round}
    (h : Joint.Lone hsb d r) : Joint.Lone hsb e r := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨c, hc, hd⟩ | ⟨c, hc, ha, hd⟩
  · exact .inl ⟨c, hc, fun hm ↦ hd (he _ (fun x h ↦ by cases h) hm)⟩
  · exact .inr ⟨c, hc, ha, fun hm ↦ hd (he _ (fun x h ↦ by cases h) hm)⟩

/-- **Guarded ledgers survive hardware growth and private-record shrinkage.** -/
theorem guarded_transport {d e : Ledger} (hg : guarded π mat y f hsb d) (hk : HwKept d.1 e.1)
    (he : PrivKept d e) : guarded π mat y f hsb e := by
  intro r hr
  exact lone_transport hsb he (hg r fun h ↦ hr (h.kept hk))

/-- **Witnessed ledgers survive hardware growth and private-record shrinkage.** -/
theorem witnessed_transport {d e : Ledger} (hw : Joint.Witnessed π mat y f hsb d)
    (hk : HwKept d.1 e.1) (he : PrivKept d e) : Joint.Witnessed π mat y f hsb e := by
  have hn {κ ν : Type} {g g' : κ → Option ν} (hk : ∀ a, g a ≠ none → g' a ≠ none) {a : κ}
      (h : g' a = none) : g a = none := Classical.byContradiction fun h' ↦ hk a h' h
  refine ⟨fun x hx hd ↦ ?_, fun x hx hd ↦ ?_, fun z hz hd ↦ ?_⟩
  · obtain ⟨r, hr, hl⟩ := hw.1 x hx (hn hk.2.1 hd)
    exact ⟨r, hr, lone_transport hsb he hl⟩
  · obtain ⟨r, hr, hl⟩ := hw.2.1 x hx (hn hk.2.2 hd)
    exact ⟨r, hr, lone_transport hsb he hl⟩
  · obtain ⟨r, hr, hl⟩ := hw.2.2 z hz (hn hk.1 hd)
    exact ⟨r, hr, lone_transport hsb he hl⟩

end transport

section global

variable (π : Equiv.Perm (X × Z)) (mat : Fin n → Paths.Mat) (y : Fin n → Paths.Round → X)
  (f : JointKey) (hsb : shakeBytes = 20480)

/-- **Every user's projection is guarded.** -/
def Guardedₙ (d : Book X Z (Coord n)) : Prop :=
  ∀ i, guarded π (mat i) (y i) f hsb (projBook i d)

/-- **Every user's projection is witnessed.** -/
def Witnessedₙ (d : Book X Z (Coord n)) : Prop :=
  ∀ i, Joint.Witnessed π (mat i) (y i) f hsb (projBook i d)

variable {π mat y f hsb}

theorem Guardedₙ.witnessed {d : Book X Z (Coord n)} (h : Guardedₙ π mat y f hsb d) :
    Witnessedₙ π mat y f hsb d :=
  fun i ↦ Joint.guarded_witnessed (h i)

/-- The projection of a user keeps its private records if the global record gains only
coordinates of another user. -/
theorem privKept_ne {i j : Fin n} (h : j ≠ i) {d e : Book X Z (Coord n)}
    {T : Finset Paths.Joint.Coord} (he : e.2 ⊆ d.2 ∪ T.map (tagEmb j)) :
    PrivKept (projBook i d) (projBook i e) := by
  intro s hs hm
  have hm' : s ∈ (projBook i (d.1, d.2 ∪ T.map (tagEmb j))).2 :=
    mem_projBook.mpr (he (mem_projBook.mp hm))
  exact (projBook_record_ne h d T hs).mp hm'

/-- **Foreign steps are free**: growing hardware and records of user `j` keep the invariant of
every other user. -/
theorem Guardedₙ.foreign {j : Fin n} {d e : Book X Z (Coord n)} (h : Guardedₙ π mat y f hsb d)
    (hk : HwKept d.1 e.1) {T : Finset Paths.Joint.Coord} (he : e.2 ⊆ d.2 ∪ T.map (tagEmb j))
    {i : Fin n} (hi : j ≠ i) : guarded π (mat i) (y i) f hsb (projBook i e) :=
  guarded_transport π (mat i) (y i) f hsb (h i) hk (privKept_ne hi he)

/-- **A step of user `j`** keeps the global invariant when it keeps `j`'s own guarded ledger,
only grows the hardware and only records `j`-tagged coordinates. -/
theorem Guardedₙ.step {j : Fin n} {d e : Book X Z (Coord n)} (h : Guardedₙ π mat y f hsb d)
    (hj : guarded π (mat j) (y j) f hsb (projBook j e)) (hk : HwKept d.1 e.1)
    {T : Finset Paths.Joint.Coord} (he : e.2 ⊆ d.2 ∪ T.map (tagEmb j)) :
    Guardedₙ π mat y f hsb e := by
  intro i
  by_cases hi : j = i
  · exact hi ▸ hj
  · exact h.foreign hk he hi

/-- Hardware growth and records of key coordinates only keep the global invariant. -/
theorem Guardedₙ.kept {d e : Book X Z (Coord n)} (h : Guardedₙ π mat y f hsb d)
    (hk : HwKept d.1 e.1) (he : ∀ s : Coord n, s ∈ e.2 → s ∈ d.2 ∨ ∃ x, s = .inl (.inr x)) :
    Guardedₙ π mat y f hsb e := by
  intro i
  refine guarded_transport π (mat i) (y i) f hsb (h i) hk fun s hs hm ↦ ?_
  rcases he _ (mem_projBook.mp hm) with hd | ⟨x, hx⟩
  · exact mem_projBook.mpr hd
  · rcases s with (r | x') | c
    · cases hx
    · exact (hs x' rfl).elim
    · cases hx

/-- **Witnesses survive foreign steps** likewise. -/
theorem Witnessedₙ.step {j : Fin n} {d e : Book X Z (Coord n)} (h : Witnessedₙ π mat y f hsb d)
    (hj : Joint.Witnessed π (mat j) (y j) f hsb (projBook j e)) (hk : HwKept d.1 e.1)
    {T : Finset Paths.Joint.Coord} (he : e.2 ⊆ d.2 ∪ T.map (tagEmb j)) :
    Witnessedₙ π mat y f hsb e := by
  intro i
  by_cases hi : j = i
  · exact hi ▸ hj
  · exact witnessed_transport π (mat i) (y i) f hsb (h i) hk (privKept_ne hi he)

end global

end leanSphincs.QuantumGame.Multi.Qrpm
