module

public import Proof.Qrpm.Plan
public import Proof.Qrpm.Swap
public import Proof.Qrpm.SwitchCore

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open scoped ENNReal

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S] [Nonempty S]

/-- Switching lemma: a test `F` of a uniform permutation is bounded by tests `G v` of the
permutation forced onto `(u v, v)` for uniform `v`, plus the probability of a bad pair, when
`G v` agrees with `F` on the permutations fitting each good pair. -/
theorem avg_switch (u : (J → S) → J → S) (hu : UniqueFit u)
    (F : Equiv.Perm S → ℝ≥0∞) (G : (J → S) → Equiv.Perm S → ℝ≥0∞)
    (hF : ∀ π, F π ≤ 1) (hG : ∀ v π, G v π ≤ 1)
    (hFG : ∀ v π, Good (u v) v → Fits (u v) v π → F π = G v π) :
    avg F ≤ (avg fun v : J → S ↦ avg fun π ↦ G v (force (u v) v π)) +
      avg (fun v : J → S ↦ flag (¬Good (u v) v)) :=
  avg_switch_of force (fun _ _ h g ↦ avg_force h g) u hu F G hF hG hFG

end leanSphincs.QuantumGame.Qrpm
