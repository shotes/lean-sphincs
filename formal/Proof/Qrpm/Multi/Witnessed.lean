module

public import Proof.Qrpm.Multi.Record

@[expose] public section

/-!
# The union of the structural installations and its witnesses

The global structural layer is the union of every user's frozen masks over the shared keys
(`unionMasks`, left-biased by user index through `joinHw`). A cell is present in the union iff it
is present in some constituent (`joinDb_ne_none`).

* `union_h_witness`, `union_k_witness`, `union_k'_witness`: a present cell of the union is the
  output capacity, entering rate or intermediate rate of a round of some user.
* `witnessed_union_h`, `witnessed_union_k`, `witnessed_union_k'`: on `Witnessedₙ`, a cell of the
  union missing from the shared hardware has a lone witness round of a constituent user for its
  address, against that user's projected record.
* `hwKept_union`: once every constituent row is installed, the union is present in the hardware.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged
  _root_.leanSphincs.QuantumGame.StaticWave _root_.leanSphincs.QuantumGame.StaticWave.Support
  _root_.leanSphincs.QuantumBridge _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

section join

variable {n : ℕ} {κ ν : Type}

/-- The first present value over the users, in index order. -/
def joinDb (g : Fin n → κ → Option ν) : κ → Option ν :=
  fun a ↦ (List.finRange n).findSome? fun i ↦ g i a

/-- **A cell is present in the union iff in a constituent.** -/
theorem joinDb_ne_none {g : Fin n → κ → Option ν} {a : κ} :
    joinDb g a ≠ none ↔ ∃ i, g i a ≠ none := by
  simp only [joinDb, ne_eq, List.findSome?_eq_none_iff, List.mem_finRange, true_implies,
    not_forall]

theorem joinDb_eq_none {g : Fin n → κ → Option ν} {a : κ} :
    joinDb g a = none ↔ ∀ i, g i a = none := by
  simp only [joinDb, List.findSome?_eq_none_iff, List.mem_finRange, true_implies]

variable {X Z : Type}

/-- **The union of hardwirings**, left-biased by user index. -/
def joinHw (W : Fin n → Hw X Z) : Hw X Z :=
  (joinDb fun i ↦ (W i).1, joinDb fun i ↦ (W i).2.1, joinDb fun i ↦ (W i).2.2)

end join

variable [Params] {n : ℕ} (π : Equiv.Perm (X × Z)) (mat : Fin n → Paths.Mat)
  (y : Fin n → Paths.Round → X) (f : JointKey) (hsb : shakeBytes = 20480)

/-- **The global structural layer**: the union of every user's frozen masks, shared keys. -/
noncomputable def unionMasks : Hw X Z := joinHw fun i ↦ frozen (mat i) π (y i) f

theorem union_h_witness {z : Z} (h : (unionMasks π mat y f).1 z ≠ none) :
    ∃ i r, capAt (mat i) π (y i) f r = z := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  exact ⟨i, (Joint.frozen_h_isSome (mat i) π (y i) f z).mp (Option.isSome_iff_ne_none.mpr hi)⟩

theorem union_k_witness {x : X} (h : (unionMasks π mat y f).2.1 x ≠ none) :
    ∃ i r, xp (mat i) (y i) r = x := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  exact ⟨i, (Joint.frozen_k_isSome (mat i) π (y i) f x).mp (Option.isSome_iff_ne_none.mpr hi)⟩

theorem union_k'_witness {x : X} (h : (unionMasks π mat y f).2.2 x ≠ none) :
    ∃ i r, (midAt (mat i) π (y i) f r).1 = x := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  exact ⟨i, (Joint.frozen_k'_isSome (mat i) π (y i) f x).mp (Option.isSome_iff_ne_none.mpr hi)⟩

variable {π mat y f hsb} {d : Book X Z (Coord n)}

/-- **A missing `H` cell of the union has a lone witness round of a constituent user.** -/
theorem witnessed_union_h (hw : Witnessedₙ π mat y f hsb d) {z : Z}
    (h : (unionMasks π mat y f).1 z ≠ none) (hd : d.1.1 z = none) :
    ∃ i r, capAt (mat i) π (y i) f r = z ∧ Joint.Lone hsb (projBook i d) r := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  obtain ⟨r, hr, hl⟩ := (hw i).2.2 z (Option.isSome_iff_ne_none.mpr hi) hd
  exact ⟨i, r, hr, hl⟩

/-- **A missing `K` cell of the union has a lone witness round of a constituent user.** -/
theorem witnessed_union_k (hw : Witnessedₙ π mat y f hsb d) {x : X}
    (h : (unionMasks π mat y f).2.1 x ≠ none) (hd : d.1.2.1 x = none) :
    ∃ i r, xp (mat i) (y i) r = x ∧ Joint.Lone hsb (projBook i d) r := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  obtain ⟨r, hr, hl⟩ := (hw i).1 x (Option.isSome_iff_ne_none.mpr hi) hd
  exact ⟨i, r, hr, hl⟩

/-- **A missing `K'` cell of the union has a lone witness round of a constituent user.** -/
theorem witnessed_union_k' (hw : Witnessedₙ π mat y f hsb d) {x : X}
    (h : (unionMasks π mat y f).2.2 x ≠ none) (hd : d.1.2.2 x = none) :
    ∃ i r, (midAt (mat i) π (y i) f r).1 = x ∧ Joint.Lone hsb (projBook i d) r := by
  obtain ⟨i, hi⟩ := joinDb_ne_none.mp h
  obtain ⟨r, hr, hl⟩ := (hw i).2.1 x (Option.isSome_iff_ne_none.mpr hi) hd
  exact ⟨i, r, hr, hl⟩

/-- **Installed constituents cover the union**: if every constituent row is present in the
hardware, so is every row of the union. -/
theorem hwKept_union {W : Hw X Z} (h : ∀ i, HwKept (frozen (mat i) π (y i) f) W) :
    HwKept (unionMasks π mat y f) W := by
  refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨i, hi⟩ := joinDb_ne_none.mp hz
    exact (h i).1 z hi
  · obtain ⟨i, hi⟩ := joinDb_ne_none.mp hx
    exact (h i).2.1 x hi
  · obtain ⟨i, hi⟩ := joinDb_ne_none.mp hx
    exact (h i).2.2 x hi

/-- Each constituent lies in the union. -/
theorem hwKept_constituent (i : Fin n) : HwKept (frozen (mat i) π (y i) f) (unionMasks π mat y f) :=
  ⟨fun _ hz ↦ joinDb_ne_none.mpr ⟨i, hz⟩, fun _ hx ↦ joinDb_ne_none.mpr ⟨i, hx⟩,
    fun _ hx ↦ joinDb_ne_none.mpr ⟨i, hx⟩⟩

end leanSphincs.QuantumGame.Multi.Qrpm
