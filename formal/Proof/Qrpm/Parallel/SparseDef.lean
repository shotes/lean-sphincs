module

public import Proof.Quantum.Sponge.Database

@[expose] public section

/-!
# Sparse permutation lines

For two rates `x, x'`, the *line hits* of a permutation `π` of `X × Z` are the ordered capacity
pairs `(a, b)` whose points `(x, a)` and `(x', b)` are distinct but have images of equal rate.
`SparseLines π` bounds their number by `8192` for every ordered pair of lines, before any database
is chosen.
-/

namespace Quantum.Sponge.Short

open Finset

variable {X Z : Type} [Fintype Z] [DecidableEq X] [DecidableEq Z]

/-- The ordered capacity pairs `(a, b)` with `(x, a) ≠ (x', b)` whose images under `π` share
their rate. -/
def lineHits (π : Equiv.Perm (X × Z)) (x x' : X) : Finset (Z × Z) :=
  univ.filter fun ab : Z × Z ↦ (x, ab.1) ≠ (x', ab.2) ∧ (π (x, ab.1)).1 = (π (x', ab.2)).1

/-- **Sparse lines**: every ordered pair of lines has at most `8192` hits. -/
def SparseLines (π : Equiv.Perm (X × Z)) : Prop :=
  ∀ x x' : X, #(lineHits π x x') ≤ 8192

theorem mem_lineHits {π : Equiv.Perm (X × Z)} {x x' : X} {ab : Z × Z} :
    ab ∈ lineHits π x x' ↔ (x, ab.1) ≠ (x', ab.2) ∧ (π (x, ab.1)).1 = (π (x', ab.2)).1 := by
  simp [lineHits]

instance [Fintype X] (π : Equiv.Perm (X × Z)) : Decidable (SparseLines π) :=
  inferInstanceAs (Decidable (∀ x x' : X, #(lineHits π x x') ≤ 8192))

end Quantum.Sponge.Short

end
