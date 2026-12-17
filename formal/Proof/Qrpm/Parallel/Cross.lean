module

public import Proof.Qrpm.Parallel.Short
public import Proof.Qrpm.Parallel.SparseDef

@[expose] public section

/-!
# Short crossings: what a fresh capacity row must avoid

Common part of the two capacity counts of the parallel QRPM transition (`CrossK`, `CrossKPrime`).
A fresh `k` or `k'` row is harmless for the short event `TargetBad7` once it keeps `Good7` and
every short tail of the update is an old short tail or ends at a capacity outside the domain of
`D.h`: then every short reach of the update is an old short reach, for **every** output map and
target at once (`Reach7.of_tails7`, `not_mem_targetBad7_of_tails7`).

* `domK D`, `domK' D`: the occupied keys of `D.k`, `D.k'`;
* `card_lineShift_le`: on `SparseLines π`, at most `8192` shifts `y` send `(x, c + y)` to the rate
  of some other point of the line `x'`, whatever `c`;
* `crossBound T = 2^16 (T + 1)^2`, the numerator of the port fraction `c(T) = crossBound T / 2^512`.
-/

namespace Quantum.Sponge.Short

open Quantum Quantum.Sponge Finset

variable {X Z Y : Type} [AddCommGroup Z] {π : Equiv.Perm (X × Z)} {D D' : Dbs X Z}

/-- The occupied keys of `D.k`; its card is `D.k.size`. -/
def domK [Fintype X] (D : Dbs X Z) : Finset X :=
  univ.filter fun x ↦ (D.k x).isSome

/-- The occupied keys of `D.k'`; its card is `D.k'.size`. -/
def domK' [Fintype X] (D : Dbs X Z) : Finset X :=
  univ.filter fun x ↦ (D.k' x).isSome

theorem mem_domK [Fintype X] {x : X} : x ∈ domK D ↔ (D.k x).isSome := by
  simp [domK]

theorem mem_domK' [Fintype X] {x : X} : x ∈ domK' D ↔ (D.k' x).isSome := by
  simp [domK']

theorem card_domK [Fintype X] : #(domK D) = D.k.size := rfl

theorem card_domK' [Fintype X] : #(domK' D) = D.k'.size := rfl

theorem mem_domK_of_eq [Fintype X] {x : X} {a : Z} (h : D.k x = some a) : x ∈ domK D :=
  mem_domK.2 (by simp [h])

theorem mem_domK'_of_eq [Fintype X] {x : X} {b : Z} (h : D.k' x = some b) : x ∈ domK' D :=
  mem_domK'.2 (by simp [h])

/-! ## Short reaches along a harmless update -/

/-- `D'` is a **harmless** update of `D`: it extends `D` on `k`, `k'` with the same `h`, is short
good, and each of its short tails is an old short tail or ends outside the domain of `D.h`. -/
def Harmless (π : Equiv.Perm (X × Z)) (D D' : Dbs X Z) : Prop :=
  Extends D' D ∧ D'.h = D.h ∧ Good7 π D' ∧ ∀ t z, Tail7 π D' t z → Tail7 π D t z ∨ D.h z = none

section Transfer

variable [AddCommGroup X] {out : X → Y}

/-- If `D'` extends `D` with the same `h`, and every short tail of `D'` is a short tail of `D` or
ends outside the domain of `D.h`, every short reach of `D'` is a short reach of `D`. -/
theorem Reach7.of_tails7 (hE : Extends D' D) (hh : D'.h = D.h)
    (hT : ∀ t z, Tail7 π D' t z → Tail7 π D t z ∨ D.h z = none) {t : List X} {y : Y}
    (h : Reach7 π D' out t y) : Reach7 π D out t y := by
  obtain ⟨⟨z, xi, w, hht, hw, rfl⟩, hl⟩ := h
  rw [hh] at hw
  rcases hT t z ⟨hht.isTail, hl⟩ with ht | hz
  · exact ⟨⟨z, xi, w, hht.of_isTail hE ht.1, hw, rfl⟩, hl⟩
  · simp [hz] at hw

/-- **No new short output.** A good update whose short tails are old or end outside `D.h` stays
outside every short target event that `D` avoids. -/
theorem not_mem_targetBad7_of_tails7 {tgt : List X → Option Y} (hD : D ∉ TargetBad7 π out tgt)
    (hE : Extends D' D) (hh : D'.h = D.h) (hG : Good7 π D')
    (hT : ∀ t z, Tail7 π D' t z → Tail7 π D t z ∨ D.h z = none) :
    D' ∉ TargetBad7 π out tgt := by
  rintro (h | ⟨t, y, ht, hr⟩)
  · exact h hG
  · exact hD (.inr ⟨t, y, ht, hr.of_tails7 hE hh hT⟩)

/-- A harmless update stays outside every short target event `D` avoids, for every output map
and target at once. -/
theorem Harmless.not_mem_targetBad7 {tgt : List X → Option Y} (h : Harmless π D D')
    (hD : D ∉ TargetBad7 π out tgt) : D' ∉ TargetBad7 π out tgt :=
  not_mem_targetBad7_of_tails7 hD h.1 h.2.1 h.2.2.1 h.2.2.2

end Transfer

/-! ## Sparse lines under a shift -/

section Sparse

variable [Fintype Z] [DecidableEq X] [DecidableEq Z]

open Classical in
/-- On `SparseLines π`, at most `8192` shifts `y` put `(x, c + y)` at the rate of a different
point `(x', b)`, whichever `b`: translate the line hits by `-c`. -/
theorem card_lineShift_le (hS : SparseLines π) (x x' : X) (c : Z) :
    #(univ.filter fun y : Z ↦ ∃ b, (x, c + y) ≠ (x', b) ∧ (π (x, c + y)).1 = (π (x', b)).1) ≤
      8192 := by
  refine le_trans (card_le_card fun y hy ↦ ?_)
    (card_image_le.trans (hS x x') : #((lineHits π x x').image fun ab ↦ ab.1 - c) ≤ 8192)
  obtain ⟨b, hne, he⟩ := (mem_filter.1 hy).2
  exact mem_image.2 ⟨(c + y, b), mem_lineHits.2 ⟨hne, he⟩, add_sub_cancel_left c y⟩

end Sparse

/-! ## The port numerator -/

/-- The numerator of the port fraction `c(T) = 2^16 (T + 1)^2 / 2^512` of a fresh `k` or `k'`
row, with `T` a bound on each table of the database. -/
def crossBound (T : ℕ) : ℕ := 2 ^ 16 * (T + 1) ^ 2

/-- The `k` count: `T + 1` predecessors, each excluding `18 T + 8192 T + 18 T` values. -/
theorem crossK_count_le (T : ℕ) : (T + 1) * (T * 18 + T * 8192 + T * 18) ≤ crossBound T := by
  unfold crossBound
  nlinarith [Nat.zero_le T]

/-- The `k'` count: `2 T + 1` new capacities, `T (18 (T + 1) + 8192 T)` continuations and
`18 T^2` new-new collisions. -/
theorem crossK'_count_le (T : ℕ) :
    (T + 1) + T + T * ((T + 1) * 18) + T * (T * 8192) + T * (T * 18) ≤ crossBound T := by
  unfold crossBound
  nlinarith [Nat.zero_le T]

end Quantum.Sponge.Short

end
