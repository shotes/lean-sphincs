module

public import Proof.Quantum.Parallel.Backward
public import Proof.Quantum.StaticWave.Award

@[expose] public section

/-!
# Compiled layers as one state map

A width-`N` source layer is first serialized (`Parallel.callMacro`) and then each of its scalar
calls is replaced by a compiled block (`Compiler.translate`), for example the six-call simulation
of a permutation call. The result is a program without signing requests, run as one state map
`flow` against the direct steps of the runtime.

* `award_flow`: the generic award game passes through such a prefix at its post-state
  (the `award` form of `pruned_flow`).
* `flow_bind`: consecutive prefixes compose as state maps.
* `compiledMacro`: the translated layer, with at most `n * N` direct calls
  (`compiledMacro_charge_direct`) and no signing request (`compiledMacro_charge_signing`);
  `translate_expand_direct` unfolds a source layer to it.
-/

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {I : Type}
  {A B : QReg} (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M))

/-- Two prefixes without return value run as one: the flow of the second from the post-state of
the first. -/
theorem flow_matrix_bind {B' : QReg} (y : QComp (QuantumGame.spec (wires ports X Z)) A B Unit)
    (z : QComp (QuantumGame.spec (wires ports X Z)) B B' Unit) (ρ : SubState (A × R.D)) :
    (flow ports R (y.bind fun _ ↦ z) ρ ()).matrix =
      (flow ports R z (flow ports R y ρ ()) ()).matrix := by
  unfold flow
  erw [run₂_bind, DSubInstrument.matrix_post, DSubInstrument.branch_bind_apply,
    tsum_fintype, Fintype.sum_unique]
  rfl

theorem flow_bind {B' : QReg} (y : QComp (QuantumGame.spec (wires ports X Z)) A B Unit)
    (z : QComp (QuantumGame.spec (wires ports X Z)) B B' Unit) (ρ : SubState (A × R.D)) :
    flow ports R (y.bind fun _ ↦ z) ρ () = flow ports R z (flow ports R y ρ ()) () :=
  SubState.ext (flow_matrix_bind ports R y z ρ)

/-! ## The award game through a prefix -/

variable (v : (s : S) → D s) (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (Pay : Output → SubState (U × R.D) → ℝ≥0∞)

/-- **The award game through a prefix without signing requests**: the same log and memo, the
continuation at the post-state of the prefix. -/
theorem award_flow (hP : ∀ o, Payoff (Pay o))
    (y : QComp (QuantumGame.spec (wires ports X Z)) A B Unit)
    (hy : IFreeM.IsChargeBound y (charge signing) 0)
    (g : Unit → QComp (QuantumGame.spec (wires ports X Z)) B U F) (l : Log) (t : Memo)
    (ρ : SubState (A × R.D)) :
    award ports R v sg G Pay (logSigns logLeaf (y.bind g) l) t ρ =
      award ports R v sg G Pay (logSigns logLeaf (g ()) l) t (flow ports R y ρ ()) := by
  have pay := award_payoff ports R v sg G Pay hP (logSigns logLeaf (g ()) l) t
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    exact congrArg _ (SubState.ext (flow_matrix_pure ports R ρ).symm)
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    change (∑' b, award ports R v sg G Pay (logSigns logLeaf ((k b).bind g) l) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) = _
    refine (tsum_congr fun b ↦ ih b (hy.2 _) g _ pay).trans ?_
    refine (pay.weight.bind ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ (runtimeOf (directOf ports R) fun _ ↦ none).run₂ .instruments (k b)) () ρ).symm.trans
      ?_
    refine congrArg _ (SubState.ext ?_)
    unfold flow
    rw [run₂_primBind]
    rfl
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i =>
      change (∑' r, award ports R v sg G Pay (logSigns logLeaf ((k r).bind g) l) t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)) = _
      refine (tsum_congr fun r ↦ ih r (hy.2 _) g _ pay).trans ?_
      refine (pay.weight.bind (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ (runtimeOf (directOf ports R) fun _ ↦ none).run₂ .instruments (k r)) ()
        ρ).symm.trans ?_
      refine congrArg _ (SubState.ext ?_)
      unfold flow
      rw [run₂_queryBind]
      rfl

/-! ## Compiled layers -/

section compiled

variable {I' : Type} {Rs : I' → QReg} {n N : ℕ} (C : Compiler Rs (wires ports X Z) n)

/-- Compilation preserves sequencing of programs with a return value. -/
theorem translate_bind {A B B' : QReg} {α β : Type}
    (y : QComp (QuantumGame.spec Rs) A B α) (g : α → QComp (QuantumGame.spec Rs) B B' β) :
    C.translate (y.bind g) = QuantumComp₂.bind (C.translate y) fun a ↦ C.translate (g a) := by
  refine (IFreeM.substitute_bind C.subst y _).trans
    (congrArg (IFreeM.bind _) (funext fun _ ↦ funext fun p ↦ ?_))
  obtain ⟨h, a⟩ := p
  cases h
  rfl

/-- The compiled program of a source layer `i`: the serialized scalar calls of the layer, each
replaced by its block. -/
noncomputable def compiledMacro (i : Fin N → I') (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N Rs i × E) :
    QComp (QuantumGame.spec (wires ports X Z)) A (QReg.of (Parallel.reg N Rs i × E)) Unit :=
  C.translate (Parallel.callMacro i E e)

/-- A compiled layer makes at most `n * N` direct calls. -/
theorem compiledMacro_charge_direct (i : Fin N → I') (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N Rs i × E) :
    IFreeM.IsChargeBound (compiledMacro ports C i E e) (charge direct) (n * N) :=
  IFreeM.IsChargeBound.substitute_mul C.subst n (fun A a ↦ by
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact (IFreeM.isChargeBound_bind
          (isChargeBound_embed_direct (isTotalQueryBound_frameBlock (C.cost i) E ℓ))
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0).mono (by simp [charge, direct])
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩)
    (Parallel.callMacro_charge_direct i E e)

/-- A compiled layer makes no signing request. -/
theorem compiledMacro_charge_signing (i : Fin N → I') (E : QReg) {A : QReg}
    (e : A ≃ Parallel.reg N Rs i × E) :
    IFreeM.IsChargeBound (compiledMacro ports C i E e) (charge signing) 0 :=
  IFreeM.IsChargeBound.substitute C.subst (fun A a ↦ by
      rcases a with o | ⟨i | m, E, ℓ⟩
      · exact ⟨Nat.zero_le _, fun _ ↦ trivial⟩
      · exact IFreeM.isChargeBound_bind (n₂ := 0)
          (isChargeBound_embed_signing (frameBlock (C.blk i) E ℓ) 0)
          fun _ _ ↦ IFreeM.isChargeBound_pure _ 0
      · exact ⟨le_rfl, fun _ ↦ trivial⟩)
    (Parallel.callMacro_charge_signing i E e)

/-- A compiled source layer, followed by its continuation. -/
theorem translate_expand_direct (i : Fin N → I') (E : QReg) {A B : QReg} {α : Type}
    (e : A ≃ Parallel.reg N Rs i × E)
    (k : Unit → QComp (QuantumGame.spec (Parallel.reg N Rs))
      (QReg.of (Parallel.reg N Rs i × E)) B α) :
    C.translate (Parallel.expand
      (QuantumComp₂.queryBind (spec := QuantumGame.spec (Parallel.reg N Rs)) (.direct i) E e k)) =
      (compiledMacro ports C i E e).bind fun _ ↦ C.translate (Parallel.expand (k ())) := by
  rw [Parallel.expand_queryBind_direct]
  exact translate_bind ports C _ _

end compiled

end leanSphincs.QuantumGame.StaticWave.Cut
