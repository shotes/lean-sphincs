module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.EvalDist.Monad.UniformTable

/-!
# The random permutation model

Keccak-f[1600] is modelled as a uniformly random permutation `π` of its state, which every party
queries and the adversary also inverts (`π⁻¹`). This file has the lazily sampled permutation, the
oracles of the model, the run of a computation in it, its cost in calls of `π` and `π⁻¹`, and the
eagerly sampled counterpart (`uniformPermutation`, `permutationImpl`) proved equivalent in
`Statements/RandomPermutationModel.lean`.

## External dependencies

This module depends on:
- **VCVio**: `OracleSpec`, `OracleComp`, `ProbComp`, `unifSpec`, `QueryImpl`, `simulateQ`,
  `SampleableType` and the uniform draw `$ᵗ` (`uniformSample`).
- **Mathlib**: `Equiv.Perm`, `Fintype`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

/-! ## The state of the permutation -/

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

/-! ## The random permutation: `π` and `π⁻¹`, lazily sampled -/

/-- A query to a permutation `π` of `S`: forward `π x` or inverse `π⁻¹ y`. -/
inductive PermutationQuery (S : Type) where
  | forward (x : S)
  | inverse (y : S)
  deriving DecidableEq

/-- The two oracles of a permutation of `S`: a query, answered in `S`. -/
abbrev permutationOracleSpec (S : Type) : OracleSpec (PermutationQuery S) := PermutationQuery S →ₒ S

/-- The state of a lazily sampled permutation: the edges `(x, π x)` fixed so far, newest first. -/
abbrev PermutationEdges (S : Type) := List (S × S)

variable {S : Type} [DecidableEq S]

/-- `π x`, when the edges fix it. -/
def forwardLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, x => if a = x then some b else forwardLookup E x

/-- `π⁻¹ y`, when the edges fix it. -/
def inverseLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, y => if b = y then some a else inverseLookup E y

variable [Fintype S] [SampleableType S]

/-- A uniform draw from the points outside `excludedPoints` (from all of `S` if the list covers `S`,
which the lazy permutation never needs). -/
noncomputable def uniformAvoiding (excludedPoints : List S) : ProbComp S :=
  if h : ∃ y : S, y ∉ excludedPoints then
    letI : Nonempty {y // y ∉ excludedPoints} := ⟨⟨h.choose, h.choose_spec⟩⟩
    letI : SampleableType {y // y ∉ excludedPoints} :=
      SampleableType.subtype S (· ∉ excludedPoints)
    Subtype.val <$> ($ᵗ {y // y ∉ excludedPoints})
  else $ᵗ S

/-- The lazily sampled random permutation. A recorded point is answered from the edges; a fresh `π x`
is drawn uniformly outside the current range, a fresh `π⁻¹ y` uniformly outside the current domain,
and the edge is recorded. -/
noncomputable def lazyRandomPermutation :
    QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun E =>
      match forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd)
  | .inverse y => StateT.mk fun E =>
      match inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst)

/-! ## The oracles of the model and a game's run -/

/-- The oracles of the model: coins, `π` and `π⁻¹` on Keccak states. -/
abbrev RandomPermutationOracles := unifSpec + permutationOracleSpec KeccakState

/-- The cost of a query of the model in permutation calls: one for `π` or `π⁻¹`, none for a coin. -/
def permutationCallCost : RandomPermutationOracles.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A call `π x` of the permutation. -/
def queryPermutation (x : KeccakState) : OracleComp RandomPermutationOracles KeccakState :=
  liftM (RandomPermutationOracles.query (.inr (.forward x)))

/-- The oracles of the model answered: the coins as they are, `π` and `π⁻¹` lazily sampled. -/
noncomputable def lazyRandomPermutationOracles :
    QueryImpl RandomPermutationOracles (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => lazyRandomPermutation q

/-- A computation run in the model: its queries answered by the lazily sampled random permutation,
starting with no edge. -/
noncomputable def runWithRandomPermutation {α : Type}
    (game : OracleComp RandomPermutationOracles α) : ProbComp α :=
  (simulateQ lazyRandomPermutationOracles game).run' []

/-! ## The eagerly sampled random permutation

Sampling a uniformly random bijection of `KeccakState` at the start and answering `π` and `π⁻¹`
with it; `Statements/RandomPermutationModel.lean` proves that this gives the same output
distribution as `runWithRandomPermutation`. -/

/-- The model's oracles answered by a fixed permutation: coins as they are, `π` and `π⁻¹` its values. -/
def permutationImpl (σ : Equiv.Perm KeccakState) : QueryImpl RandomPermutationOracles ProbComp
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

/-- A uniformly random permutation of the Keccak state. -/
noncomputable def uniformPermutation : ProbComp (Equiv.Perm KeccakState) :=
  letI := SampleableType.ofFintype (Equiv.Perm KeccakState)
  $ᵗ (Equiv.Perm KeccakState)

end leanSphincs.Model
