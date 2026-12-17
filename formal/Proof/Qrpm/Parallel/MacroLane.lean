module

public import Proof.Qrpm.Assembly.CoreSim
public import Proof.Quantum.Parallel.Serial
public import Proof.Quantum.Read.NoBot

@[expose] public section

/-!
# The lane-major scalar macro as a controlled basis map

The exact scalar tree of one parallel layer is the serialized layer `Parallel.callMacro` compiled
by the six-call simulator `simCompiler π`. This file computes it, against any runtime of the three
sponge ports whose ports are **table oracles of reads of the private register** (`Tables`), as one
basis map of the joint register, controlled by the private register and leaving it unchanged.

* `RunsAs` helpers for local commands (`runsAs_pure`, `runsAs_relabel`) and for a call of a direct
  port whose step is a basis map (`runsAs_queryD`).
* **The simulated call** (`runsAs_simCall_tables`): at every basis state `d` of the private register
  the call runs as the call of `φ_d = spongePerm (h d, k d, k' d) π` (`Tables.phi`), including the
  copy of the input into the scratch register, its uncomputation and removal.
* **The serialized layer** (`runsAs_serialPrefix_ctrl`, `runsAs_layer_ctrl`): the calls on the
  wires `0, …, k - 1` act by `prefixPerm`, and the whole layer by the pointwise action
  `act P (rpmAct φ_d)`, against any runtime whose steps are controlled basis permutations.
* **A runtime in the decompressed basis** (`branch_run₂_conjReg`,
  `branch_run₂_of_runsAs_conjReg`): a program that runs as a basis map in the runtime conjugated by
  a Hermitian involution `C` of the private register runs, in the original runtime, as that basis
  map conjugated by `1 ⊗ C`.
* **The compiled layer is a call** (`run₂_translate_callMacro`): the exact scalar tree runs as the
  call of the layer against the oracle that the serialized compiled blocks implement.
-/

open Matrix
open scoped Kronecker

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.Sponge IPFunctor
open leanSphincs.QuantumGame.Qrpm.Core (simBlock simCompiler)
open leanSphincs.QuantumGame.Parallel (serialPrefix wireCall split others onWire prefixPerm
  compiler callMacro prefixPerm_full)

/-! ## Basis-map runs of local commands and direct calls -/

section cmds

variable {sp : QuantumOracleSpec.{0, 0}} {R : QuantumRuntime sp} {A B : QReg}

theorem runsAs_pure :
    RunsAs R (QuantumComp₂.pure () : QuantumComp₂ LocalSig.instruments.{0} sp A A Unit) id := by
  rw [RunsAs, QuantumRuntime.run₂_pure, SubInstrument.branch_pure_self, basisMatrix_id,
    MatrixMap.conj_one]

theorem runsAs_relabel (e : A ≃ B) :
    RunsAs R (QComp.act (spec := sp) (SubInstrument.relabel e)) (Prod.map e id) := by
  rw [RunsAs, QuantumRuntime.run₂_act, SubInstrument.bind_pure, DSubInstrument.branch_frame_apply,
    SubInstrument.branch_relabel, MatrixMap.amplify_conj, basisMatrix_kronecker_one]

/-- The fixed-register run of a single call is its call step. -/
theorem branch_run₂_query (i : sp.Port) (E : QReg) (ℓ : A ≃ sp.In i × E) (r : sp.Result i) :
    (R.run₂ .instruments (QuantumComp₂.query (L := LocalSig.instruments.{0}) i E ℓ)).branch r =
      (R.queryStep i E ℓ).branch r := by
  rw [QuantumRuntime.run₂_query, SubInstrument.bind_pure]

/-- Sequencing with a continuation that ignores the unit value runs the composite basis map. -/
theorem RunsAs.bind' {C : QReg} {x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit}
    {y : QuantumComp₂ LocalSig.instruments.{0} sp B C Unit} {f : A × R.D → B × R.D}
    {g : B × R.D → C × R.D} (hx : RunsAs R x f) (hy : RunsAs R y g) :
    RunsAs R (x.bind fun _ ↦ y) (g ∘ f) :=
  RunsAs.bind (y := fun _ ↦ y) hx hy

/-- A call of a direct port runs as its regrouped basis map, when the port's step is one. -/
theorem runsAs_queryD {I : Type} {Rg : I → QReg} (O : QuantumRuntime (directSpec Rg)) (i : I)
    (g : Rg i × O.D → Rg i × O.D) (hg : (O.step i).branch () = MatrixMap.conj (basisMatrix g))
    (E : QReg) {A : QReg} (ℓ : A ≃ Rg i × E) :
    RunsAs O (QuantumComp₂.query (L := LocalSig.instruments.{0}) (spec := directSpec Rg) i E ℓ)
      (QuantumRuntime.queryEquivOut (Rg i) O.D E ∘ Prod.map g id ∘
        QuantumRuntime.queryEquivIn ℓ O.D) := by
  rw [RunsAs, QuantumRuntime.run₂_query, SubInstrument.bind, DSubInstrument.branch_bind_unit,
    SubInstrument.branch_pure_self, LinearMap.id_comp]
  exact branch_queryStep_of_basis O g hg E ℓ

end cmds

/-! ## Runtimes in a conjugated basis -/

section conj

variable {sp : QuantumOracleSpec.{0, 0}} (R : QuantumRuntime sp) (C : Matrix R.D R.D ℂ)
  (hC : C * C = 1) (hCh : Cᴴ = C)

/-- The fixed-register run in the conjugated basis is the conjugated run. -/
theorem branch_run₂_conjReg {A B : QReg} {α : Type}
    (x : QuantumComp₂ LocalSig.instruments.{0} sp A B α) (a : α) :
    ((conjReg R C hC hCh).run₂ .instruments x).branch a =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ C) ∘ₗ (R.run₂ .instruments x).branch a ∘ₗ
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) := by
  refine LinearMap.ext fun ρ ↦ ?_
  have h := run_conjReg R C hC hCh .instruments x ⟨B, rfl, a⟩
    (MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) ρ)
  have hc := LinearMap.congr_fun (conj_one_kronecker_comp_self R C hC (E := A)) ρ
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hc
  rw [hc] at h
  exact h

/-- **Back from the decompressed basis.** A program running as the basis map `f` in the runtime
conjugated by `C` runs in the original runtime as `f` conjugated by `1 ⊗ C`. -/
theorem branch_run₂_of_runsAs_conjReg {A B : QReg}
    {x : QuantumComp₂ LocalSig.instruments.{0} sp A B Unit} {f : A × R.D → B × R.D}
    (hx : RunsAs (conjReg R C hC hCh) x f) :
    (R.run₂ .instruments x).branch () =
      MatrixMap.conj ((1 : Matrix B B ℂ) ⊗ₖ C) ∘ₗ MatrixMap.conj (basisMatrix f) ∘ₗ
        MatrixMap.conj ((1 : Matrix A A ℂ) ⊗ₖ C) := by
  have h := branch_run₂_conjReg R C hC hCh x ()
  rw [RunsAs] at hx
  rw [← hx, h]
  refine LinearMap.ext fun ρ ↦ ?_
  have hA := LinearMap.congr_fun (conj_one_kronecker_comp_self R C hC (E := A)) ρ
  have hB := conj_one_kronecker_comp_self R C hC (E := B)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hA ⊢
  rw [hA]
  exact (LinearMap.congr_fun hB _).symm

end conj

/-! ## Controlled sponge ports -/

section ctrl

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z]

/-- **Decompressed sponge ports**: each port of `R` is the table oracle of a read of the private
register (`|a, y⟩|d⟩ ↦ |a, y + read d a⟩|d⟩`). -/
structure Tables (R : QuantumRuntime (directSpec (spongeIn X Z))) where
  /-- The read of `h`. -/
  h : R.D → Z → X
  /-- The read of `k`. -/
  k : R.D → X → Z
  /-- The read of `k'`. -/
  k' : R.D → X → Z
  step_h : (R.step .h).branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv h))
  step_k : (R.step .k).branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv k))
  step_k' : (R.step .k').branch () = MatrixMap.conj (basisMatrix (tableOracleEquiv k'))

variable {R : QuantumRuntime (directSpec (spongeIn X Z))} (t : Tables R)

/-- The permutation simulated at the basis state `d` of the private register. -/
def Tables.phi (π : Equiv.Perm (X × Z)) (d : R.D) : Equiv.Perm (X × Z) :=
  spongePerm (t.h d, t.k d, t.k' d) π

/-- The controlled basis map that permutes the state register by `e d`. -/
def onC {F D : Type} (e : D → Equiv.Perm (X × Z)) : ((X × Z) × F) × D → ((X × Z) × F) × D :=
  fun q ↦ ((e q.2 q.1.1, q.1.2), q.2)

variable (F : QReg)

theorem runsAs_stateGate_ctrl (e : Equiv.Perm (X × Z)) :
    RunsAs R (stateGate.{0} F e) (onC (F := F) fun _ ↦ e) :=
  (runsAs_isoGate _ _).congr fun _ ↦ rfl

theorem runsAs_sigmaK_ctrl :
    RunsAs R (sigmaK.{0} F) (onC (F := F) fun d ↦ capacityRound (t.k d)) := by
  unfold sigmaK
  exact (runsAs_query R .k _ t.step_k F _).congr fun _ ↦ rfl

theorem runsAs_sigmaK'_ctrl :
    RunsAs R (sigmaK'.{0} F) (onC (F := F) fun d ↦ capacityRound (t.k' d)) := by
  unfold sigmaK'
  exact (runsAs_query R .k' _ t.step_k' F _).congr fun _ ↦ rfl

theorem runsAs_omegaH_ctrl :
    RunsAs R (omegaH.{0} F) (onC (F := F) fun d ↦ rateRound (t.h d)) := by
  unfold omegaH
  exact ((runsAs_query R .h _ t.step_h F _).bind (runsAs_isoGate _ _)).congr fun _ ↦ rfl

theorem runsAs_sigmaKInv_ctrl :
    RunsAs R (sigmaKInv.{0} F) (onC (F := F) fun d ↦ (capacityRound (t.k d))⁻¹) := by
  unfold sigmaKInv
  exact ((runsAs_stateGate_ctrl F _).bind ((runsAs_sigmaK_ctrl t F).bind
    (runsAs_stateGate_ctrl F _))).congr fun q ↦ by
      simp [onC, negCap, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_sigmaK'Inv_ctrl :
    RunsAs R (sigmaK'Inv.{0} F) (onC (F := F) fun d ↦ (capacityRound (t.k' d))⁻¹) := by
  unfold sigmaK'Inv
  exact ((runsAs_stateGate_ctrl F _).bind ((runsAs_sigmaK'_ctrl t F).bind
    (runsAs_stateGate_ctrl F _))).congr fun q ↦ by
      simp [onC, negCap, capacityRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_omegaHInv_ctrl :
    RunsAs R (omegaHInv.{0} F) (onC (F := F) fun d ↦ (rateRound (t.h d))⁻¹) := by
  unfold omegaHInv
  exact ((runsAs_stateGate_ctrl F _).bind ((runsAs_omegaH_ctrl t F).bind
    (runsAs_stateGate_ctrl F _))).congr fun q ↦ by
      simp [onC, negRate, rateRound_inv_apply, sub_eq_add_neg, add_comm]

theorem runsAs_evalPerm_ctrl (π : Equiv.Perm (X × Z)) :
    RunsAs R (evalPerm.{0} F π) (onC (F := F) (t.phi π)) := by
  unfold evalPerm
  exact ((runsAs_sigmaK_ctrl t F).bind ((runsAs_stateGate_ctrl F π).bind
    ((runsAs_sigmaK'_ctrl t F).bind (runsAs_omegaH_ctrl t F)))).congr fun _ ↦ rfl

theorem runsAs_evalPermInv_ctrl (π : Equiv.Perm (X × Z)) :
    RunsAs R (evalPermInv.{0} F π) (onC (F := F) fun d ↦ (t.phi π d)⁻¹) := by
  unfold evalPermInv
  exact ((runsAs_omegaHInv_ctrl t F).bind ((runsAs_sigmaK'Inv_ctrl t F).bind
    ((runsAs_stateGate_ctrl F π⁻¹).bind (runsAs_sigmaKInv_ctrl t F)))).congr fun q ↦ by
      simp only [onC, Tables.phi, spongePerm, _root_.mul_inv_rev, Equiv.Perm.mul_apply,
        Function.comp_apply]

theorem runsAs_evalPort_ctrl (π : Equiv.Perm (X × Z)) (p : PermutationPort) :
    RunsAs R (evalPort.{0} F π p) (onC (F := F) fun d ↦ portPerm (t.phi π d) p) := by
  cases p
  exacts [runsAs_evalPerm_ctrl t F π, runsAs_evalPermInv_ctrl t F π]

/-- **The simulated call, controlled.** At every basis state `d` of the private register, the
simulated call of port `p` runs as the call of `φ_d`. -/
theorem runsAs_simCall_tables (π : Equiv.Perm (X × Z)) (p : PermutationPort) {E A : QReg}
    (ℓ : A ≃ (qrpmSpec (X × Z)).In p × E) :
    RunsAs R (simCall.{0} π p E ℓ) fun q ↦ callMap (D := R.D) (t.phi π q.2) p ℓ q := by
  unfold simCall
  refine ((runsAs_isoGate _ _).bind ((runsAs_evalPort_ctrl t _ π p).bind
    ((runsAs_isoGate _ _).bind (runsAs_evalPort_ctrl t _ π (flipPort p))))).bind_coGate _ _ _
    fun q ↦ ?_
  simp [onC, copyIn, addInto, copyOut, callMap, portPerm_flipPort_apply]

/-- The block of a game port runs as the port's action of `φ_d`. -/
theorem runsAs_simBlock (π : Equiv.Perm (X × Z)) (i : Bool) :
    RunsAs R (simBlock π i) fun q ↦ (rpmAct (t.phi π q.2) i q.1, q.2) := by
  cases i
  · have h := (runsAs_simCall_tables t π .forward (E := U) (A := QReg.of ((X × Z) × (X × Z)))
      (Equiv.prodPUnit ((X × Z) × (X × Z))).symm).bind
      (y := fun _ ↦ isoGate.{0} (A := callReg X Z .forward U)
        (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
        (Equiv.prodPUnit ((X × Z) × (X × Z))).injective)
      (runsAs_isoGate _ _)
    exact h.congr fun _ ↦ rfl
  · have h := (runsAs_simCall_tables t π .inverse (E := U) (A := QReg.of ((X × Z) × (X × Z)))
      (Equiv.prodPUnit ((X × Z) × (X × Z))).symm).bind
      (y := fun _ ↦ isoGate.{0} (A := callReg X Z .inverse U)
        (B := QReg.of ((X × Z) × (X × Z))) (Equiv.prodPUnit _)
        (Equiv.prodPUnit ((X × Z) × (X × Z))).injective)
      (runsAs_isoGate _ _)
    exact h.congr fun _ ↦ rfl

end ctrl

/-! ## The serialized layer against controlled permutations -/

section serial

variable {I : Type} {Rg : I → QReg} {P : ℕ} {O : QuantumRuntime (directSpec Rg)}
  (G : (i : I) → O.D → Equiv.Perm (Rg i))
  (hO : ∀ i, (O.step i).branch () = MatrixMap.conj (basisMatrix fun q : Rg i × O.D ↦ (G i q.2 q.1, q.2)))
  (b : Fin P → I)

include hO in
theorem runsAs_wireCall_ctrl (j : Fin P) :
    RunsAs O (wireCall Rg b j) fun q ↦ (onWire b j (G (b j) q.2) q.1, q.2) :=
  ((runsAs_queryD O (b j) _ (hO (b j)) _ _).bind (runsAs_relabel _)).congr fun _ ↦ rfl

include hO in
/-- The calls on the first `k` wires permute those wires, controlled by the private register. -/
theorem runsAs_serialPrefix_ctrl (k : ℕ) (hk : k ≤ P) :
    RunsAs O (serialPrefix Rg b k hk) fun q ↦ (prefixPerm b (fun i ↦ G i q.2) k hk q.1, q.2) := by
  induction k with
  | zero => exact runsAs_pure.congr fun _ ↦ rfl
  | succ k ih =>
    exact ((ih (Nat.le_of_succ_le hk)).bind (runsAs_wireCall_ctrl G hO b ⟨k, hk⟩)).congr
      fun _ ↦ rfl

include hO in
/-- **The serialized layer** acts by the pointwise action, controlled by the private register. -/
theorem runsAs_layer_ctrl :
    RunsAs O (serialPrefix Rg b P le_rfl) fun q ↦ (act P (fun i ↦ G i q.2) b q.1, q.2) :=
  (runsAs_serialPrefix_ctrl G hO b P le_rfl).congr fun q ↦ by rw [prefixPerm_full]

end serial

/-! ## The compiled layer is one call -/

section compiled

variable {I J : Type} {Rs : I → QReg} {Rt : J → QReg} {n P : ℕ} (c : Compiler Rs Rt n)

/-- Running a compiled fixed-register program is running the source program against the oracle
of the compiled blocks. -/
theorem run₂_translate (O : QuantumRuntime (directSpec Rt)) (sign : Req → Resp) {A B : QReg}
    {α : Type} (y : QComp (QuantumGame.spec Rs) A B α) :
    (runtimeOf O sign).run₂ .instruments (c.translate y) =
      (runtimeOf (c.oracle O) sign).run₂ .instruments y :=
  congrArg (DSubInstrument.comap _ (QuantumComp₂.leafEquiv B α).injective)
    (c.run_translate O sign y)

/-- **The serialized layer is a call.** Against any scalar runtime, `callMacro` runs as the call
of the layer against the oracle of the serialized layers. -/
theorem run₂_callMacro_eq (O : QuantumRuntime (directSpec Rs)) (sign : Req → Resp)
    (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P Rs i × E) :
    (runtimeOf O sign).run₂ .instruments (callMacro i E ℓ) =
      ((compiler P Rs).oracle O).queryStep i E ℓ :=
  Parallel.run₂_callMacro i E ℓ O sign

/-- **The exact scalar tree is a call.** The compiled serialized layer runs as the call of the
layer against the oracle of the serialized compiled blocks. -/
theorem run₂_translate_callMacro (O : QuantumRuntime (directSpec Rt)) (sign : Req → Resp)
    (i : Fin P → I) (E : QReg) {A : QReg} (ℓ : A ≃ reg P Rs i × E) :
    (runtimeOf O sign).run₂ .instruments (c.translate (callMacro i E ℓ)) =
      ((compiler P Rs).oracle (c.oracle O)).queryStep i E ℓ :=
  (run₂_translate c O sign _).trans (run₂_callMacro_eq (c.oracle O) sign i E ℓ)

end compiled

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro

end
