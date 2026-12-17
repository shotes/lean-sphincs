module

public import Proof.Qrpm.Parallel.MacroStages
public import Proof.Qrpm.Parallel.MacroCount

@[expose] public section

/-!
# Lane input weights of the two schedules

The counting weight of a call depends only on its input register and the private register. In the
decompressed basis both schedules run as basis maps, so their total counting weights are counting
masses (`MacroCount.DRuns`), and the counts are computed lane by lane:

* `simBlock_cnt`: the scalar block of one game port counts, at every basis state, the six inputs of
  its six calls: those of the simulated call `simCall` (two of each port), in the order
  `stages`;
* `layerCore_cnt`: the layer-major block counts, for every lane, the same six inputs, at the six
  synchronized sublayers.

The **input to substep `u` of lane `j`** is the same scratch state in both executions
(`stages`): other lanes act on other scratch and response factors, never on the private register.
Hence the lane-major and the layer-major counts agree lane by lane (`laneCnt`).
-/

open Matrix
open scoped Kronecker ENNReal

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge IPFunctor Round Schedule
open leanSphincs.QuantumGame.Qrpm.Core (simBlock simCompiler)

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-! ## The scalar block -/

section scalar

variable {R : QuantumRuntime (directSpec (spongeIn X Z))}
  (rd : (i : SpongePort) → R.D → Addr X Z i → Round.Resp X Z i)
  (hh : (R.step .h).branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv (rdH rd))))
  (hk : (R.step .k).branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK rd))))
  (hk' : (R.step .k').branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv (rdK' rd))))
  (mp : (p : SpongePort) → (Addr X Z p × Round.Resp X Z p) × R.D → ℕ)

/-- The decompressed sponge ports of `R`, read by `rd`. -/
def Tables.ofRd : Tables R where
  h := rdH rd
  k := rdK rd
  k' := rdK' rd
  step_h := hh
  step_k := hk
  step_k' := hk'

theorem queryMap_injective {I : Type} {Rg : I → QReg} {O : QuantumRuntime (directSpec Rg)} {i : I}
    (g : Rg i × O.D ≃ Rg i × O.D) (E : QReg) {A : QReg} (ℓ : A ≃ Rg i × E) :
    Function.Injective (QuantumRuntime.queryEquivOut (Rg i) O.D E ∘ Prod.map g id ∘
      QuantumRuntime.queryEquivIn ℓ O.D) :=
  (QuantumRuntime.queryEquivOut _ _ _).injective.comp
    ((g.injective.prodMap Function.injective_id).comp (QuantumRuntime.queryEquivIn ℓ O.D).injective)

variable (F : QReg)

theorem dr_stateGate (e : Equiv.Perm (X × Z)) :
    DRuns R (mOfMp mp) (stateGate.{0} F e) (onC (F := F) fun _ ↦ e) 0 :=
  (DRuns.isoGate _ _).congr (fun _ ↦ rfl) fun _ ↦ rfl

include hk in
theorem dr_sigmaK :
    DRuns R (mOfMp mp) (sigmaK.{0} F) (onC (F := F) fun t ↦ capacityRound (rdK rd t))
      fun q ↦ mp .k (view X Z .k q.1.1, q.2) := by
  have hr : RunsAs R (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := spongeSpec X Z)
      (A := stateReg X Z F) .k F (Equiv.refl _)) _ :=
    runsAs_query.{0} R .k _ hk F (A := stateReg X Z F) (Equiv.refl _)
  have hq := DRuns.queryD (O := R) (m := mOfMp mp) (A := stateReg X Z F) (SpongePort.k) F
    (Equiv.refl _) hr (queryMap_injective (I := SpongePort) (Rg := spongeIn X Z) (O := R)
      (i := .k) (A := stateReg X Z F) (tableOracleEquiv (rdK rd)) F (Equiv.refl _))
  exact hq.congr (fun _ ↦ rfl) fun _ ↦ rfl

include hk' in
theorem dr_sigmaK' :
    DRuns R (mOfMp mp) (sigmaK'.{0} F) (onC (F := F) fun t ↦ capacityRound (rdK' rd t))
      fun q ↦ mp .k' (view X Z .k' q.1.1, q.2) := by
  have hr : RunsAs R (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := spongeSpec X Z)
      (A := stateReg X Z F) .k' F (Equiv.refl _)) _ :=
    runsAs_query.{0} R .k' _ hk' F (A := stateReg X Z F) (Equiv.refl _)
  have hq := DRuns.queryD (O := R) (m := mOfMp mp) (A := stateReg X Z F) (SpongePort.k') F
    (Equiv.refl _) hr (queryMap_injective (I := SpongePort) (Rg := spongeIn X Z) (O := R)
      (i := .k') (A := stateReg X Z F) (tableOracleEquiv (rdK' rd)) F (Equiv.refl _))
  exact hq.congr (fun _ ↦ rfl) fun _ ↦ rfl

include hh in
theorem dr_omegaH :
    DRuns R (mOfMp mp) (omegaH.{0} F) (onC (F := F) fun t ↦ rateRound (rdH rd t))
      fun q ↦ mp .h (view X Z .h q.1.1, q.2) := by
  have hr : RunsAs R (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := spongeSpec X Z)
      (A := stateReg X Z F) .h F ((Equiv.prodComm X Z).prodCongr (Equiv.refl F))) _ :=
    runsAs_query.{0} R .h _ hh F (A := stateReg X Z F)
      ((Equiv.prodComm X Z).prodCongr (Equiv.refl F))
  have hq := DRuns.queryD (O := R) (m := mOfMp mp) (A := stateReg X Z F) (SpongePort.h) F
    ((Equiv.prodComm X Z).prodCongr (Equiv.refl F)) hr
    (queryMap_injective (I := SpongePort) (Rg := spongeIn X Z) (O := R)
      (i := .h) (A := stateReg X Z F) (tableOracleEquiv (rdH rd)) F
      ((Equiv.prodComm X Z).prodCongr (Equiv.refl F)))
  have hi := DRuns.isoGate (R := R) (m := mOfMp mp)
    (A := QReg.of ((spongeSpec X Z).Out .h × F)) (B := stateReg X Z F)
    (Prod.map Prod.swap (id : F → F)) (Prod.swap_injective.prodMap Function.injective_id)
  exact (hq.bind' hi).congr (fun _ ↦ rfl) fun _ ↦ by
    simp only [Pi.add_apply, Pi.zero_apply, Function.comp_apply, add_zero]
    rfl

include hh hk hk' in
/-- The in-place evaluation of `φ`, with its count. -/
theorem dr_evalPerm (π : Equiv.Perm (X × Z)) :
    ∃ n, DRuns R (mOfMp mp) (evalPerm.{0} F π)
      (onC (F := F) fun t ↦ (Tables.ofRd rd hh hk hk').phi π t) n ∧
      ∀ q, n q = mp .k (view X Z .k q.1.1, q.2) +
        (mp .k' (view X Z .k' (π (capacityRound (rdK rd q.2) q.1.1)), q.2) +
          mp .h (view X Z .h (capacityRound (rdK' rd q.2) (π (capacityRound (rdK rd q.2) q.1.1))),
            q.2)) :=
  ⟨_, ((dr_sigmaK rd hk mp F).bind' ((dr_stateGate mp F π).bind' ((dr_sigmaK' rd hk' mp F).bind'
    (dr_omegaH rd hh mp F)))).congr (fun _ ↦ rfl) (fun _ ↦ rfl), fun q ↦ by
      simp only [Pi.add_apply, Function.comp_apply, zero_add]
      rfl⟩

theorem dr_capInv (k : R.D → X → Z) (hc : DRuns R (mOfMp mp) (sigmaK.{0} F)
      (onC (F := F) fun t ↦ capacityRound (k t)) fun q ↦ mp .k (view X Z .k q.1.1, q.2)) :
    DRuns R (mOfMp mp) (sigmaKInv.{0} F) (onC (F := F) fun t ↦ (capacityRound (k t))⁻¹)
      fun q ↦ mp .k (view X Z .k (negCap X Z q.1.1), q.2) :=
  ((dr_stateGate mp F _).bind' (hc.bind' (dr_stateGate mp F _))).congr
    (fun q ↦ by simp [onC, negCap, capacityRound_inv_apply, sub_eq_add_neg, add_comm])
    fun q ↦ by
      simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add, add_zero]
      rfl

theorem dr_capInv' (k : R.D → X → Z) (hc : DRuns R (mOfMp mp) (sigmaK'.{0} F)
      (onC (F := F) fun t ↦ capacityRound (k t)) fun q ↦ mp .k' (view X Z .k' q.1.1, q.2)) :
    DRuns R (mOfMp mp) (sigmaK'Inv.{0} F) (onC (F := F) fun t ↦ (capacityRound (k t))⁻¹)
      fun q ↦ mp .k' (view X Z .k' (negCap X Z q.1.1), q.2) :=
  ((dr_stateGate mp F _).bind' (hc.bind' (dr_stateGate mp F _))).congr
    (fun q ↦ by simp [onC, negCap, capacityRound_inv_apply, sub_eq_add_neg, add_comm])
    fun q ↦ by
      simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add, add_zero]
      rfl

theorem dr_rateInv (h : R.D → Z → X) (hc : DRuns R (mOfMp mp) (omegaH.{0} F)
      (onC (F := F) fun t ↦ rateRound (h t)) fun q ↦ mp .h (view X Z .h q.1.1, q.2)) :
    DRuns R (mOfMp mp) (omegaHInv.{0} F) (onC (F := F) fun t ↦ (rateRound (h t))⁻¹)
      fun q ↦ mp .h (view X Z .h (negRate X Z q.1.1), q.2) :=
  ((dr_stateGate mp F _).bind' (hc.bind' (dr_stateGate mp F _))).congr
    (fun q ↦ by simp [onC, negRate, rateRound_inv_apply, sub_eq_add_neg, add_comm])
    fun q ↦ by
      simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, zero_add, add_zero]
      rfl

include hh hk hk' in
/-- The in-place evaluation of `φ⁻¹`, with its count. -/
theorem dr_evalPermInv (π : Equiv.Perm (X × Z)) :
    ∃ n, DRuns R (mOfMp mp) (evalPermInv.{0} F π)
      (onC (F := F) fun t ↦ ((Tables.ofRd rd hh hk hk').phi π t)⁻¹) n ∧
      ∀ q, n q = mp .h (view X Z .h (negRate X Z q.1.1), q.2) +
        (mp .k' (view X Z .k' (negCap X Z ((rateRound (rdH rd q.2))⁻¹ q.1.1)), q.2) +
          mp .k (view X Z .k (negCap X Z (π⁻¹ ((capacityRound (rdK' rd q.2))⁻¹
            ((rateRound (rdH rd q.2))⁻¹ q.1.1)))), q.2)) :=
  ⟨_, ((dr_rateInv mp F _ (dr_omegaH rd hh mp F)).bind' ((dr_capInv' mp F _ (dr_sigmaK' rd hk' mp F)).bind'
    ((dr_stateGate mp F π⁻¹).bind' (dr_capInv mp F _ (dr_sigmaK rd hk mp F))))).congr
    (fun q ↦ by
      simp only [onC, Tables.phi, Tables.ofRd, spongePerm, _root_.mul_inv_rev, Equiv.Perm.mul_apply,
        Function.comp_apply])
    (fun _ ↦ rfl), fun q ↦ by
      simp only [Pi.add_apply, Function.comp_apply, zero_add]
      rfl⟩

include hh hk hk' in
/-- **The count of a scalar block**: the six call inputs of its lane, in the order `stages`. -/
theorem simBlock_cnt (π : Equiv.Perm (X × Z)) (b : Bool) :
    DRuns R (mOfMp mp) (simBlock π b) (fun q ↦ (rpmAct (phiOf rd π q.2) b q.1, q.2))
      (fun q ↦ laneCnt rd π mp b (inOf b q.1).1 q.2) := by
  cases b
  · obtain ⟨n₁, h₁, hn₁⟩ := dr_evalPerm rd hh hk hk' mp (callReg X Z .forward U) π
    obtain ⟨n₂, h₂, hn₂⟩ := dr_evalPermInv rd hh hk hk' mp (callReg X Z .forward U) π
    have hBody := (DRuns.isoGate (R := R) (m := mOfMp mp) (A := QReg.of ((X × Z) × (X × Z)))
      (B := stateReg X Z (callReg X Z .forward U))
      (copyIn (Equiv.prodPUnit ((X × Z) × (X × Z))).symm) (copyIn_injective _)).bind'
      (h₁.bind' ((DRuns.isoGate (R := R) (m := mOfMp mp) (addInto .forward U)
        (addInto .forward U).injective).bind' h₂))
    have hCall := DRuns.bind_coGate hBody (copyOut .forward U) (copyOut_injective .forward U)
      (fun q ↦ callMap (D := R.D) (phiOf rd π q.2) .forward
        (Equiv.prodPUnit ((X × Z) × (X × Z))).symm q)
      (fun q ↦ by simp [onC, copyIn, addInto, copyOut, callMap, portPerm, Tables.phi,
        Tables.ofRd, phiOf])
    have hBlk := hCall.bind' (DRuns.isoGate (R := R) (m := mOfMp mp)
      (A := callReg X Z .forward U) (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
      (Equiv.prodPUnit ((X × Z) × (X × Z))).injective)
    refine hBlk.congr (fun _ ↦ rfl) fun q ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, add_zero, zero_add, hn₁, hn₂,
      laneCnt, Fin.sum_univ_six, add_assoc, ← negRate_rateRound_negRate,
      ← negCap_capacityRound_negCap]
    rfl
  · obtain ⟨n₁, h₁, hn₁⟩ := dr_evalPermInv rd hh hk hk' mp (callReg X Z .inverse U) π
    obtain ⟨n₂, h₂, hn₂⟩ := dr_evalPerm rd hh hk hk' mp (callReg X Z .inverse U) π
    have hBody := (DRuns.isoGate (R := R) (m := mOfMp mp) (A := QReg.of ((X × Z) × (X × Z)))
      (B := stateReg X Z (callReg X Z .inverse U))
      (copyIn (Equiv.prodPUnit ((X × Z) × (X × Z))).symm) (copyIn_injective _)).bind'
      (h₁.bind' ((DRuns.isoGate (R := R) (m := mOfMp mp) (addInto .inverse U)
        (addInto .inverse U).injective).bind' h₂))
    have hCall := DRuns.bind_coGate hBody (copyOut .inverse U) (copyOut_injective .inverse U)
      (fun q ↦ callMap (D := R.D) (phiOf rd π q.2) .inverse
        (Equiv.prodPUnit ((X × Z) × (X × Z))).symm q)
      (fun q ↦ by simp [onC, copyIn, addInto, copyOut, callMap, portPerm, Tables.phi,
        Tables.ofRd, phiOf])
    have hBlk := hCall.bind' (DRuns.isoGate (R := R) (m := mOfMp mp)
      (A := callReg X Z .inverse U) (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
      (Equiv.prodPUnit ((X × Z) × (X × Z))).injective)
    refine hBlk.congr (fun _ ↦ rfl) fun q ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply, add_zero, zero_add, hn₁, hn₂,
      laneCnt, Fin.sum_univ_six, add_assoc, onC, Tables.phi, Tables.ofRd, spongePerm,
      _root_.mul_inv_rev, Equiv.Perm.coe_mul, ← negRate_rateRound_negRate,
      ← negCap_capacityRound_negCap]
    rfl

end scalar

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro

end
