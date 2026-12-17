module

public import Proof.Quantum.Compat.Oracles
public import Proof.Quantum.Compile.Basic
public import Proof.Quantum.Sponge.Simulate

@[expose] public section

/-! # The bidirectional permutation game against three random functions

Each forward or inverse XOR call of a game adversary on the registers `rpmReg (X × Z)` is
compiled into Sponge's in-place simulation `simCall` (two calls each of `h`, `k`, `k'`) followed
by a relabelling (`simBlock`). Against the oracles of fixed functions `t`, the blocks implement
exactly the unitary oracle of `φ = spongePerm t π` and `φ⁻¹` (`oracle_simBlock`), on arbitrary
entangled inputs, so for every honest functionality and every adversary the compiled adversary
has the same winning mass (`win_simulate`), with six direct calls per call (`simCompiler`), the
signing requests unchanged. -/

namespace leanSphincs.QuantumGame.Qrpm.Core

open _root_.Quantum _root_.Quantum.Sponge IPFunctor

section total

variable {L : LocalSig} {s : QuantumOracleSpec.{0, 0}} [Fintype s.Port] [DecidableEq s.Port]
  {W : QReg → Type} {A : QReg}

/-- A budget on each port bounds the total number of calls by its sum. -/
theorem isTotalQueryBound_of_isQueryBound (x : QuantumComp L s W A) (b : s.Port → ℕ)
    (hx : x.IsQueryBound b) : x.IsTotalQueryBound (∑ i, b i) := by
  induction x using QuantumComp.inductionOn generalizing b with
  | pure _ _ => exact QuantumComp.isTotalQueryBound_pure _ _
  | primBind _ o k ih =>
    rw [QuantumComp.isQueryBound_primBind_iff] at hx
    exact (QuantumComp.isTotalQueryBound_primBind_iff _ _ _).2 fun c ↦ ih c b (hx c)
  | queryBind _ j E ℓ k ih =>
    rw [QuantumComp.isQueryBound_queryBind_iff] at hx
    obtain ⟨hj, hk⟩ := hx
    have hs : ∑ i, Function.update b j (b j - 1) i + 1 = ∑ i, b i := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _
        (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      omega
    refine (QuantumComp.isTotalQueryBound_queryBind_iff _ _ _ _ _).2 ⟨by omega, fun r ↦ ?_⟩
    exact (ih r _ (hk r)).mono (by omega)

end total

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-- The port of the permutation oracle behind a game port. -/
def portOf : Bool → PermutationPort
  | false => .forward
  | true => .inverse

/-- The block of a game port: the simulated call on the port register, then the removal of the
trivial remainder. -/
noncomputable def simBlock (π : Equiv.Perm (X × Z)) : (i : Bool) →
    Block (spongeIn X Z) (rpmReg (X × Z) i)
  | false => (simCall.{0} π .forward U (Equiv.prodPUnit ((X × Z) × (X × Z))).symm).bind fun _ ↦
      isoGate (A := callReg X Z .forward U) (B := QReg.of ((X × Z) × (X × Z)))
        (Equiv.prodPUnit _) (Equiv.prodPUnit _).injective
  | true => (simCall.{0} π .inverse U (Equiv.prodPUnit ((X × Z) × (X × Z))).symm).bind fun _ ↦
      isoGate (A := callReg X Z .inverse U) (B := QReg.of ((X × Z) × (X × Z)))
        (Equiv.prodPUnit _) (Equiv.prodPUnit _).injective

theorem simBlock_cost (π : Equiv.Perm (X × Z)) (i : Bool) :
    QuantumComp.IsTotalQueryBound (simBlock π i) 6 := by
  have h (p : PermutationPort) :
      ((simCall.{0} (A := QReg.of ((X × Z) × (X × Z))) π p U
        (Equiv.prodPUnit ((X × Z) × (X × Z))).symm).bind fun _ ↦
        isoGate (A := callReg X Z p U) (B := QReg.of ((X × Z) × (X × Z)))
          (Equiv.prodPUnit _) (Equiv.prodPUnit _).injective).IsQueryBound fun _ ↦ 2 :=
    (QuantumComp₂.isQueryBound_bind (isQueryBound_simCall π p _)
      fun _ ↦ isQueryBound_isoGate _ _ 0).mono fun _ ↦ le_rfl
  cases i
  · exact (isTotalQueryBound_of_isQueryBound _ _ (h .forward)).mono (by simp; decide)
  · exact (isTotalQueryBound_of_isQueryBound _ _ (h .inverse)).mono (by simp; decide)

/-- The six-call compiler of one permutation `π` behind the functions. -/
noncomputable def simCompiler (π : Equiv.Perm (X × Z)) :
    Compiler (rpmReg (X × Z)) (spongeIn X Z) 6 where
  blk := simBlock π
  cost := simBlock_cost π

/-- The oracles of fixed functions as a direct oracle. -/
noncomputable abbrev fnDirect (t : SpongeKeys X Z) : QuantumRuntime (directSpec (spongeIn X Z)) :=
  spongeFnRuntime t.1 t.2.1 t.2.2

theorem branch_unitaryOracle (act : Action (rpmReg (X × Z))) (i : Bool) (r : Unit) :
    ((unitaryOracle act).step i).branch r =
      MatrixMap.conj (basisMatrix (Prod.map (act i) (id : Unit → Unit))) := by
  change (((SubInstrument.relabel (act i)).frame Unit).branch r) = _
  rw [DSubInstrument.branch_frame_apply, SubInstrument.branch_relabel, MatrixMap.amplify_conj,
    basisMatrix_kronecker_one]

theorem run₂_simBlock (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (i : Bool) :
    (fnDirect t).run₂ .instruments (simBlock π i) =
      (unitaryOracle (rpmAct (spongePerm t π))).step i := by
  refine DSubInstrument.ext (funext fun r ↦ ?_)
  rw [branch_unitaryOracle]
  cases i
  · have h1 := runsAs_simCall.{0} (E := U) (A := QReg.of ((X × Z) × (X × Z))) t.1 t.2.1 t.2.2
      π .forward (Equiv.prodPUnit ((X × Z) × (X × Z))).symm
    have h2 := runsAs_isoGate.{0} (R := spongeFnRuntime t.1 t.2.1 t.2.2)
      (A := callReg X Z .forward U) (B := QReg.of ((X × Z) × (X × Z)))
      (Equiv.prodPUnit _) (Equiv.prodPUnit ((X × Z) × (X × Z))).injective
    have hr := h1.bind (y := fun _ ↦ isoGate.{0} (A := callReg X Z .forward U)
      (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
      (Equiv.prodPUnit ((X × Z) × (X × Z))).injective) h2
    refine hr.trans (congrArg _ (congrArg _ (funext fun q ↦ ?_)))
    rfl
  · have h1 := runsAs_simCall.{0} (E := U) (A := QReg.of ((X × Z) × (X × Z))) t.1 t.2.1 t.2.2
      π .inverse (Equiv.prodPUnit ((X × Z) × (X × Z))).symm
    have h2 := runsAs_isoGate.{0} (R := spongeFnRuntime t.1 t.2.1 t.2.2)
      (A := callReg X Z .inverse U) (B := QReg.of ((X × Z) × (X × Z)))
      (Equiv.prodPUnit _) (Equiv.prodPUnit ((X × Z) × (X × Z))).injective
    have hr := h1.bind (y := fun _ ↦ isoGate.{0} (A := callReg X Z .inverse U)
      (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
      (Equiv.prodPUnit ((X × Z) × (X × Z))).injective) h2
    refine hr.trans (congrArg _ (congrArg _ (funext fun q ↦ ?_)))
    rfl

theorem oracle_simBlock (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) :
    (simCompiler π).oracle (fnDirect t) = unitaryOracle (rpmAct (spongePerm t π)) := by
  change QuantumRuntime.mk U (SubState.basis ()) _ = QuantumRuntime.mk U (SubState.basis ()) _
  exact congrArg _ (funext (run₂_simBlock t π))

/-- **Exact simulation.** For any honest functionality, the compiled adversary against the
oracles of `t` wins exactly as the adversary against `spongePerm t π` and its inverse. -/
theorem win_simulate (t : SpongeKeys X Z) (π : Equiv.Perm (X × Z)) (h : Honest)
    (a : Adversary (rpmReg (X × Z))) :
    winOf (fnDirect t) h ((simCompiler π).compile a) = win (rpmAct (spongePerm t π)) h a := by
  rw [(simCompiler π).winOf_compile, oracle_simBlock]
  rfl

/-- The compiled adversary makes at most six direct calls per call and the same requests. -/
theorem bounded_simulate (π : Equiv.Perm (X × Z)) {a : Adversary (rpmReg (X × Z))} {q s : ℕ}
    (ha : Bounded a q s) : Bounded ((simCompiler π).compile a) (6 * q) s :=
  (simCompiler π).bounded ha

end leanSphincs.QuantumGame.Qrpm.Core
