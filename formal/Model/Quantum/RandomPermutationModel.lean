module

public import Model.SignatureScheme
public import VCVio.Quantum.Oracle.ClassicalCalls
public import VCVio.Quantum.Oracle.Model
public import Mathlib.Data.Fintype.BigOperators

/-!
# The random permutation model with quantum queries

The scheme and the adversary share one uniform permutation `π` of the 1,600-bit Keccak state.
A forward query maps `(x, y)` to `(x, y XOR π x)`; an inverse query uses `π⁻¹` instead.
A round queries any number of slots, its width, chosen classically and adaptively by the adversary
for each round; it acts on all of them at once, even when their inputs coincide or are entangled
with one another or with the adversary's private workspace. Honest scheme algorithms query the same
permutation classically and draw any needed coins uniformly.

## External dependencies

Beyond `Model/SignatureScheme.lean`, this module depends on:
- **VCVio**: `QComp`, `QuantumComp₂`, `QuantumOracleSpec`, `QuantumRuntime`,
  `QuantumRuntime.evalDist₂`, `QComp.act`, `QComp.coinImpl`, `OracleComp`, `ProbComp`, and
  `simulateQ`.
- **QuantumFoundations** (through VCVio): the registers `QReg`, the states `SubState` and
  `SubState.basis`, the operations `SubInstrument` and `SubInstrument.relabel`, and, under
  `QuantumRuntime`, `DSubInstrument`, complete positivity `MatrixMap.IsCP` and the Born rule
  `DSubInstrument.outcomeMeasure`.
- **PolyFun** (through VCVio): `IPFunctor.IFreeM` and `IPFunctor.FreeM₂`, the free monads under
  `QuantumComp₂`.
- **Cslib** (through VCVio): `PFunctor.FreeM`, the free monad under `OracleComp`.
- **Mathlib**: `MeasurableSpace`, `Equiv.Perm`, `Fintype.card`, `ENNReal`, and finite-type/equiv
  combinators.
-/

@[expose] public section

open _root_.Quantum OracleComp
open scoped ENNReal

namespace leanSphincs.Model.Quantum

/-! ## One coherent oracle for both directions of the permutation (`π` and `π⁻¹`) -/

/-- A slot holds the direction bit, the input and the register to XOR the answer into. -/
abbrev Slot := Bool × KeccakState × KeccakState

/-- The classical reversible map that the quantum oracle is built from. On each of the `width` slots
independently, it maps `(useInverse, x, y)` to `(useInverse, x, y XOR σ x)` if `useInverse` is
`false`, and to `(useInverse, x, y XOR σ⁻¹ x)` if it is `true`, the XOR taken lane by lane. The same
`σ` serves every slot. This is a permutation of the tuples of slots; nothing here is quantum yet.
`permutationRuntime` applies it to a quantum register, which is what lets the adversary query
direction and input in superposition. -/
def permutationOracle (width : ℕ) (σ : Equiv.Perm KeccakState) : Equiv.Perm (Fin width → Slot) :=
  let query : Slot → Slot := fun (useInverse, x, y) ↦
    let answer := if useInverse then σ.symm x else σ x
    (useInverse, x, y.zipWith (· ^^^ ·) answer)
  have twice : Function.Involutive query := by
    rintro ⟨useInverse, x, y⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply Vector.ext
    intro i hi
    simp [query, UInt64.xor_assoc]
  Equiv.piCongrRight fun _ ↦ twice.toPerm query

/-! ## Quantum and classical permutation oracles -/

/-- A register carrying no quantum information. -/
abbrev UnitRegister := QReg.of Unit

/-- A quantum computation with a classical result and no external quantum input or output. -/
abbrev QuantumOracleComp (spec : QuantumOracleSpec.{0, 0}) (α : Type) :=
  QComp spec UnitRegister UnitRegister α

/-- The interface of the adversary's oracle for `π` and `π⁻¹`: one port for each width `width`,
whose call acts on a quantum register of `width` slots and returns no classical information. The
width of a round is classical: the adversary chooses it for each round, possibly depending on the
outcomes of its earlier measurements and on earlier classical answers. The direction bit is part of
each slot, not a choice of port, so the adversary can choose the direction in superposition. What a
call does to the register is fixed by `permutationRuntime`. -/
abbrev QuantumPermutationOracles : QuantumOracleSpec.{0, 0} where
  Port := ℕ
  In width := QReg.of (Fin width → Slot)
  Out width := QReg.of (Fin width → Slot)
  Result _ := Unit

/-- An oracle with a classical query and a classical answer. -/
abbrev classicalOracle (Query Answer : Type) : QuantumOracleSpec.{0, 0} where
  Port := Query
  In _ := UnitRegister
  Out _ := UnitRegister
  Result _ := Answer

/-- The caller selects one of the two interfaces for each call. -/
@[reducible] scoped instance : Add QuantumOracleSpec.{0, 0} where
  add left right :=
    { Port := left.Port ⊕ right.Port
      In := Sum.elim left.In right.In
      Out := Sum.elim left.Out right.Out
      Result := Sum.elim left.Result right.Result }

/-- Classical access to `π` and `π⁻¹`, used by the honest scheme algorithms. -/
abbrev ClassicalPermutationOracle : QuantumOracleSpec.{0, 0} :=
  classicalOracle (PermutationQuery KeccakState) KeccakState

/-- The random permutation oracles of a game: rounds of parallel superposition slots for the
adversary together with classical permutation queries for the honest algorithms. -/
abbrev QuantumRandomPermutationOracles : QuantumOracleSpec.{0, 0} :=
  QuantumPermutationOracles + ClassicalPermutationOracle

/-- Query the classical permutation port without disturbing the held quantum register `B`. -/
noncomputable def callClassical {B : QReg} (q : PermutationQuery KeccakState) :
    QComp QuantumRandomPermutationOracles B B KeccakState :=
  (QuantumComp₂.query (L := LocalSig.instruments) (spec := QuantumRandomPermutationOracles)
      (Sum.inr q) B (Equiv.punitProd B).symm).bind fun answer ↦
    (QComp.act (SubInstrument.relabel (Equiv.punitProd B))).bind fun _ ↦
      QuantumComp₂.pure answer

/-- Run a classical probabilistic sampler inside a quantum program, leaving `B` untouched. -/
noncomputable def runProb {spec : QuantumOracleSpec.{0, 0}} {B : QReg} {α : Type}
    (sampler : ProbComp α) : QComp spec B B α :=
  simulateQ (QComp.coinImpl spec B) sampler

/-- Run a classical algorithm over `RandomPermutationOracles` inside a quantum program: coins are
drawn uniformly and permutation calls query the classical permutation port, leaving `B` untouched. -/
noncomputable def runClassical {B : QReg} {α : Type}
    (algorithm : OracleComp RandomPermutationOracles α) :
    QComp QuantumRandomPermutationOracles B B α :=
  simulateQ
    (QComp.coinImpl QuantumRandomPermutationOracles B + (fun q ↦ callClassical (B := B) q))
    algorithm

/-- Answer both the superposition permutation oracle, a round of `width` slots at a time, and the
classical permutation oracle using the same permutation `σ`, without disturbing the adversary's
private workspace. -/
noncomputable def permutationRuntime (σ : Equiv.Perm KeccakState) :
    QuantumRuntime QuantumRandomPermutationOracles where
  D := UnitRegister
  init := SubState.basis ()
  step
    | .inl width => (SubInstrument.relabel (permutationOracle width σ)).frame Unit
    | .inr (.forward x) => (SubInstrument.pure (σ x) : SubInstrument Unit Unit KeccakState).frame Unit
    | .inr (.inverse y) => (SubInstrument.pure (σ.symm y) : SubInstrument Unit Unit KeccakState).frame Unit

/-- Evaluate a quantum game over a uniform random permutation `σ` of `KeccakState`, returning
the probability of the event `E`. -/
noncomputable def runWithRandomPermutation {α : Type}
    (game : QuantumOracleComp QuantumRandomPermutationOracles α) (E : Set α) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)⁻¹ *
    ∑ σ : Equiv.Perm KeccakState,
      (permutationRuntime σ).evalDist₂ .instruments game (SubState.basis ()) E

end leanSphincs.Model.Quantum
