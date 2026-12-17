module

public import Proof.Qrpm.Multi.Projection
public import Proof.Qrpm.Multi.Pruned

@[expose] public section

/-!
# Reindexing the common world of the physical cut

The projection stage averages the public words `A` (with the flag of injective words outside),
then the permutation `π`, the private words `R` of all keys and the global value `w`. The physical
cut (`Pruned.cut_total`) averages the tables `T`, the public words, the round outputs `y`, `π`,
the shared keys `f`, and inside the injectivity flag the private words. The uniform global value
is the uniform triple `(T, y, f)` (`avg_world`), and the averages commute.

* `avg_reindex`: the transport for any payoff `F A π R w`.
* `compressedJ_eq_avg`: the compressed joint game of the programmed games is the left-hand side
  of `cut_total`, before the square root.
-/

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.leanSphincs.QuantumGame.Qrpm _root_.leanSphincs.QuantumGame.Qrpm.Paths
  _root_.leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged Spec Private QuantumBridge
open scoped ENNReal Classical

variable {n P : ℕ}

/-- Moving the innermost-but-three average to the inside. -/
theorem avg_inner {R T Y F : Type} [Fintype R] [Fintype T] [Fintype Y] [Fintype F]
    (H : R → T → Y → F → ℝ≥0∞) :
    (avg fun r ↦ avg fun t ↦ avg fun y ↦ avg fun f ↦ H r t y f) =
      avg fun t ↦ avg fun y ↦ avg fun f ↦ avg fun r ↦ H r t y f := by
  rw [avg_comm]
  refine avg_congr fun t ↦ ?_
  rw [avg_comm]
  exact avg_congr fun y ↦ avg_comm _

/-- **The transport of the common world**: the words outside with their injectivity flag, then
`π`, the private words and the global value, is the order tables, words, round outputs, `π`, keys,
with the private words inside the flag. -/
theorem avg_reindex (p : Profile)
    (F : (Fin n → Word) → Equiv.Perm (X × Z) → (Fin n → Bases) → @World p.params n → ℝ≥0∞) :
    (avg fun A : Fin n → Word ↦ flag (Function.Injective A) *
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun R : Fin n → Bases ↦
        avg fun w : @World p.params n ↦ F A π R w) =
      avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) *
            avg fun R : Fin n → Bases ↦ F A π R (worldOf p T y f) := by
  let _ := p.params
  have hw (A : Fin n → Word) (π : Equiv.Perm (X × Z)) (R : Fin n → Bases) :
      avg (fun w : World n ↦ F A π R w) =
        avg fun T : Fin n → Table ↦ avg fun y : Fin n → Round → X ↦ avg fun f : JointKey ↦
          F A π R (worldOf p T y f) := by
    rw [avg_world (fun T y f ↦ F A π R (worldOf p T y f))]
    exact avg_congr fun w ↦ congrArg (F A π R) (assign_world w).symm
  simp only [hw, ← avg_mul]
  refine (avg_congr fun A ↦ avg_congr fun π ↦ avg_inner _).trans ?_
  refine Eq.trans ?_ (avg_comm _)
  refine avg_congr fun A ↦ ?_
  rw [avg_comm]
  exact avg_congr fun T ↦ avg_comm _

/-- **The compressed joint game of the programmed games** is the left-hand side of
`cut_total`, before the square root. -/
theorem compressedJ_eq_avg {M : Type} [Fintype M] [DecidableEq M] (p : Profile)
    (us : Req → Mark M) (m₀ : Fin n → M) (b : Multi.Adversary n P Parallel.Rpm) :
    compressedJ p m₀ (fun A π R ↦ programmedₙ π p A R us b) =
      avg fun T : Fin n → Table ↦ avg fun A : Fin n → Word ↦
        avg fun y : Fin n → @Round p.params → X ↦ avg fun π : Equiv.Perm (X × Z) ↦
          avg fun f : JointKey ↦ flag (Function.Injective A) *
            compressedAtₙ π p A (worldOf p T y f) us m₀ b := by
  unfold compressedJ
  exact avg_reindex p fun A π R w ↦ bareₙ p m₀ (programmedₙ π p A R us b) w

end leanSphincs.QuantumGame.Multi.Qrpm

end
