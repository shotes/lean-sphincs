module

public import Proof.Qrpm.Multi.Instances
public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Qrpm.Assembly.PathsRounds
public import Proof.Quantum.Multi.Serial

@[expose] public section

/-!
# The six-call simulation of the multi-user permutation game

Each forward or inverse call of a tagged adversary on the registers `rpmReg (X × Z)` is compiled
into the six-call sponge simulation `simCompiler π` (`simulate`); every tagged signing request and
every local instrument is kept. For a multi-user parallel adversary the direct layers are first
serialized lane-major (`Multi.serial`), then simulated (`simSerial`).

* **Fixed functions** (`lawOf_simulate_fn`, `lawOf_simSerial_fn`): against the oracles of fixed
  sponge functions `t = (h, k, k')`, the compiled tagged adversary has the law (forgery, selected
  user and chronological tagged log) of the source against `spongePerm t π` and its inverse,
  respectively of the parallel adversary against the pointwise action of `spongePerm t π`.
* **The public permutation** (`winOf_permutations_sim`): at the Keccak permutation
  `keccakStateEquiv.permCongr.symm (spongePerm t π)` (`Paths.sigmaOf`) the multi-user parallel game `permutations P` (`rpmAction`) is the
  simulated serial game against `t`, for every seed vector and honest vector.
* **Change of variables on the whole payoff** (`rpmWin_eq_simSerial`): `rpmWin` is the average over
  the base permutation `π`, the sponge functions `k, k', h` and the seed vector of the simulated
  serial game against `t`, all users at the same `(π, t)`.
* **Budgets** (`taggedBounded_simulate`, `taggedBounded_simSerial`): `q` direct calls become `6 q`,
  `q` layers of width `P` become `6 (P q)` scalar sponge calls; the total and every per-user signing
  count are kept.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge QuantumBridge
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler fnDirect oracle_simBlock)
open leanSphincs.QuantumGame.Qrpm.Paths (avg_perm)

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {n P : ℕ}

/-- **The tagged six-call simulation**: each forward or inverse call becomes `simCompiler π`'s
block of two calls each of `h`, `k`, `k'`; signing requests and local operations are kept. -/
noncomputable def simulate (π : Equiv.Perm (X × Z)) (a : TaggedAdversary n (rpmReg (X × Z))) :
    TaggedAdversary n (spongeIn X Z) :=
  compile (simCompiler π) a

/-- **The simulated serial expansion** of a multi-user parallel adversary. -/
noncomputable def simSerial (π : Equiv.Perm (X × Z)) (b : Adversary n P (rpmReg (X × Z))) :
    TaggedAdversary n (spongeIn X Z) :=
  simulate π (serial P b)

theorem simulate_apply (π : Equiv.Perm (X × Z)) (a : TaggedAdversary n (rpmReg (X × Z)))
    (pk : Fin n → PK) : simulate π a pk = Compile.translate (simCompiler π) (a pk) :=
  rfl

theorem simSerial_apply (π : Equiv.Perm (X × Z)) (b : Adversary n P (rpmReg (X × Z)))
    (pk : Fin n → PK) : simSerial π b pk = Compile.translate (simCompiler π) (expand (b pk)) :=
  rfl

/-- Against any runtime of the three sponge ports, the simulation has the law of the source
against the oracle that the blocks implement. -/
theorem lawOf_simulate (π : Equiv.Perm (X × Z)) (O : QuantumRuntime (directSpec (spongeIn X Z)))
    (h : Honest n) (a : TaggedAdversary n (rpmReg (X × Z))) :
    lawOf O h (simulate π a) = lawOf ((simCompiler π).oracle O) h a :=
  lawOf_compile _ O h a

/-- **Exact simulation at fixed sponge functions**: the law of the source against
`spongePerm t π` and its inverse. -/
theorem lawOf_simulate_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (a : TaggedAdversary n (rpmReg (X × Z))) :
    lawOf (fnDirect t) h (simulate π a) =
      lawOf (unitaryOracle (rpmAct (spongePerm t π))) h a := by
  rw [lawOf_simulate, oracle_simBlock]

theorem winOf_simulate_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (a : TaggedAdversary n (rpmReg (X × Z))) :
    winOf (fnDirect t) h (simulate π a) = winOf (unitaryOracle (rpmAct (spongePerm t π))) h a := by
  rw [winOf, winOf, lawOf_simulate_fn]

/-- **The simulated serial expansion at fixed sponge functions** has the law of the multi-user
parallel adversary against the pointwise action of `spongePerm t π`. -/
theorem lawOf_simSerial_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (b : Adversary n P (rpmReg (X × Z))) :
    lawOf (fnDirect t) h (simSerial π b) = lawOf (Parallel.oracle P (rpmAct (spongePerm t π))) h b :=
  (lawOf_simulate_fn t π h (serial P b)).trans (lawOf_serial_unitary _ h b)

theorem winOf_simSerial_fn (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest n)
    (b : Adversary n P (rpmReg (X × Z))) :
    winOf (fnDirect t) h (simSerial π b) = winOf (Parallel.oracle P (rpmAct (spongePerm t π))) h b := by
  rw [winOf, winOf, lawOf_simSerial_fn]

/-- Six sponge calls per call; the total and every per-user signing count are kept. -/
theorem taggedBounded_simulate (π : Equiv.Perm (X × Z)) {a : TaggedAdversary n (rpmReg (X × Z))}
    {q B s : ℕ} (ha : TaggedBounded a q B s) : TaggedBounded (simulate π a) (6 * q) B s :=
  taggedBounded_compile _ ha

/-- `q` layers of width `P` become `6 (P q)` sponge calls; signing caps are kept. -/
theorem taggedBounded_simSerial (π : Equiv.Perm (X × Z)) {b : Adversary n P (rpmReg (X × Z))}
    {q B s : ℕ} (hb : Bounded b q B s) : TaggedBounded (simSerial π b) (6 * (P * q)) B s :=
  taggedBounded_simulate π (taggedBounded_serial hb)

end generic

/-! ## The Keccak permutation -/

section keccak

variable {n P : ℕ}

/-- The action of the Keccak permutation `sigmaOf φ` on the sponge coordinates is that of `φ`. -/
theorem rpmAction_permCongr_symm (φ : Equiv.Perm (X × Z)) :
    rpmAction (keccakStateEquiv.permCongr.symm φ) = rpmAct φ := by
  rw [rpmAction]
  exact congrArg rpmAct (Equiv.ext fun x ↦ by simp [Equiv.permCongr])

/-- **The public game at a decomposed permutation is the simulated serial game.** -/
theorem winOf_permutations_sim (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z))
    (z : Fin n → QuantumGame.Seed) (h : Honest n) (b : Adversary n P Parallel.Rpm) :
    winOf (permutations P (keccakStateEquiv.permCongr.symm (spongePerm t π), z)) h b =
      winOf (fnDirect t) h (simSerial π b) := by
  rw [winOf_simSerial_fn, permutations, rpmAction_permCongr_symm]

/-- **One change of variables on the whole payoff.** The multi-user game is the average over the
base permutation, the three sponge functions and the seed vector of the simulated serial game at
fixed functions, with every user's honest algorithms on the same decomposed permutation. -/
theorem rpmWin_eq_simSerial (p : Spec.Profile) (b : Adversary n P Parallel.Rpm) :
    rpmWin p b =
      avg fun π : Equiv.Perm (X × Z) ↦ avg fun k : X → Z ↦ avg fun k' : X → Z ↦
        avg fun h : Z → X ↦ avg fun z : Fin n → QuantumGame.Seed ↦
          winOf (fnDirect (h, k, k')) (permHonest p (keccakStateEquiv.permCongr.symm (spongePerm (h, k, k') π), z))
            (simSerial π b) := by
  rw [rpmWin, sampledWin_uniform, avg_prod (fun w : PermWorld n ↦
    winOf (permutations P w) (permHonest p w) b)]
  refine (@avg_perm p.params fun σ ↦ avg fun z : Fin n → QuantumGame.Seed ↦
    winOf (permutations P (σ, z)) (permHonest p (σ, z)) b).trans ?_
  refine avg_congr fun π ↦ avg_congr fun k ↦ avg_congr fun k' ↦ avg_congr fun h ↦
    avg_congr fun z ↦ ?_
  exact winOf_permutations_sim (h, k, k') π z _ b

end keccak

end leanSphincs.QuantumGame.Multi.Qrpm

end
