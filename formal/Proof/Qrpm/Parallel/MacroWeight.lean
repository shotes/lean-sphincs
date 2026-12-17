module

public import Proof.Quantum.Parallel.Weights
public import Proof.Quantum.Parallel.Serial

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Parallel
open scoped ENNReal ComplexOrder

section frames

variable {ψ : QuantumOracleSpec.{0,0}} (R : QuantumRuntime ψ)
  (w : ∀ i, Matrix (ψ.In i × R.D) (ψ.In i × R.D) ℂ → ℝ≥0∞) {A B : QReg}
  {W Y : QReg → Type}

private theorem weight_tail {Ω : QReg → Type 1} (x : QuantumComp .instruments ψ Ω A)
    (k : ∀ u, Ω u → QuantumComp .instruments ψ Y u)
    (hk : ∀ u a σ, R.totalWeight .instruments w (k u a) σ = 0)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments w (x.bind k) ρ = R.totalWeight .instruments w x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ a => rw [QuantumComp.pure_bind, totalWeight_pure, hk]
  | primBind _ o t ih =>
    rw [QuantumComp.primBind_bind, totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun b ↦ ih b _
  | queryBind _ i E e t ih =>
    rw [QuantumComp.queryBind_bind, totalWeight_queryBind, totalWeight_queryBind]
    exact congrArg (_ + ·) (tsum_congr fun b ↦ ih b _)

/-- Tracing out a spectator commutes with observing the inputs of a framed block.
The last local relabelling contributes no queries, even for nonlinear weights. -/
theorem totalWeight_frameBlock (blk : QComp ψ B B Unit) (E : QReg) (ℓ : A ≃ B × E)
    (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments w (frameBlock blk E ℓ) ρ =
      R.totalWeight .instruments w blk (callInput ℓ R.D ρ) := by
  rw [frameBlock]
  refine (weight_tail R w _ _ ?_ ρ).trans ?_
  · exact fun _ _ σ ↦ totalWeight_act R w _ σ
  exact tsum_congr fun j ↦ (queryWeight_ofInterp R _ _ _ ρ j).trans
    (queryWeight_liftAux R _ E _ blk ℓ ρ j)

private theorem weight_bind_unit (C : ∀ i, Set (ψ.In i × R.D))
    (hw : w = fun i ↦ diagMass (C i)) (x : QComp ψ A B Unit)
    (k : ∀ u, QuantumComp₂.Leaf B Unit u → QuantumComp .instruments ψ W u)
    {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight .instruments w (QuantumComp.bind x k) ρ = R.totalWeight .instruments w x ρ +
      R.totalWeight .instruments w (k B ⟨rfl, ()⟩) ((R.run₂ .instruments x).branch () ρ) := by
  subst w
  have h := R.totalWeight_bind .instruments (Φ := fun i ↦ MatrixMap.conj (setProj (C i)))
    (fun i ↦ MatrixMap.isCP_conj _) x k hρ
  refine (totalWeight_diagMass_eq_conj R _ C _ hρ).trans (h.trans (congrArg₂ (· + ·)
    (totalWeight_diagMass_eq_conj R _ C x hρ).symm ?_))
  rw [← (QuantumComp₂.leafEquiv B Unit).tsum_eq, tsum_eq_single ()
    (fun b hb ↦ absurd (Subsingleton.elim b ()) hb)]
  exact (totalWeight_diagMass_eq_conj R _ C _ ((R.run₂ .instruments x).posSemidef_branch_apply () hρ)).symm

end frames

variable {I J : Type} {Rs : I → QReg} {Rt : J → QReg} {n : ℕ} {W : QReg → Type} {A : QReg}
  (c : Compiler Rs Rt n) (O : QuantumRuntime (directSpec Rt)) (sgn : Req → Resp)
  (w : ∀ i, Matrix ((QuantumGame.spec Rt).In i × O.D) ((QuantumGame.spec Rt).In i × O.D) ℂ → ℝ≥0∞)

theorem totalWeight_embed (x : QuantumComp .instruments (directSpec Rt) W A)
    (ρ : Matrix (A × O.D) (A × O.D) ℂ) :
    (runtimeOf O sgn).totalWeight .instruments w (embed x) ρ =
      O.totalWeight .instruments (fun i ↦ w (.direct i)) x ρ := by
  induction x using QuantumComp.inductionOn with
  | pure _ a => erw [embed_pure, totalWeight_pure]
  | primBind _ o k ih =>
    erw [embed_primBind, totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun b ↦ ih b _
  | queryBind _ i E e k ih =>
    erw [embed_queryBind, totalWeight_queryBind, totalWeight_queryBind]
    exact congrArg (_ + ·) (tsum_congr fun b ↦ ih b _)

noncomputable def translatedWeight : ∀ i, Matrix ((QuantumGame.spec Rs).In i × O.D)
    ((QuantumGame.spec Rs).In i × O.D) ℂ → ℝ≥0∞
  | .direct i => O.totalWeight .instruments (fun j ↦ w (.direct j)) (c.blk i)
  | .sign m => w (.sign m)

variable (C : ∀ i, Set ((QuantumGame.spec Rt).In i × O.D)) (hw : w = fun i ↦ diagMass (C i))
include hw

private theorem weight_tree (i : I) (E : QReg) (ℓ : A ≃ Rs i × E)
    (g : ∀ t, {_b : ULift.{0} Unit // QReg.of (Rs i × E) = t} →
      QuantumComp .instruments (QuantumGame.spec Rt) W t)
    {ρ : Matrix (A × O.D) (A × O.D) ℂ} (hρ : ρ.PosSemidef) :
    (runtimeOf O sgn).totalWeight .instruments w (QuantumComp.bind (c.tree i E ℓ) g) ρ =
      translatedWeight c O w (.direct i) (callInput ℓ O.D ρ) +
      (runtimeOf O sgn).totalWeight .instruments w (g _ ⟨⟨()⟩, rfl⟩)
        (((c.oracle O).queryStep i E ℓ).branch () ρ) := by
  have e : QuantumComp.bind (c.tree i E ℓ) g =
      QuantumComp.bind (c.block i E ℓ) fun t l ↦ g t ⟨⟨()⟩, l.1.symm⟩ :=
    QuantumComp.bind_assoc _ _ _
  erw [e, weight_bind_unit (runtimeOf O sgn) w C hw _ _ hρ, Compiler.block,
    totalWeight_embed, totalWeight_frameBlock, run₂_embed, run₂_frameBlock]
  rfl

/-- Pull the target input costs of a compiler back to the corresponding source calls. -/
theorem totalWeight_translate (y : QuantumComp .instruments (QuantumGame.spec Rs) W A)
    {ρ : Matrix (A × O.D) (A × O.D) ℂ} (hρ : ρ.PosSemidef) :
    (runtimeOf O sgn).totalWeight .instruments w (c.translate y) ρ =
      (runtimeOf (c.oracle O) sgn).totalWeight .instruments (translatedWeight c O w) y ρ := by
  induction y using QuantumComp.inductionOn with
  | pure _ a =>
    exact (totalWeight_pure (runtimeOf O sgn) _ _ _).trans
      (totalWeight_pure (runtimeOf (c.oracle O) sgn) _ a _).symm
  | primBind _ o k ih =>
    change (runtimeOf O sgn).totalWeight .instruments w
      (QuantumComp.primBind o fun b ↦ c.translate (k b)) ρ = _
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun b ↦ ih b (((LocalSig.Interp.instruments o).frame O.D).posSemidef_branch_apply b hρ)
  | queryBind _ p E ℓ k ih =>
    cases p with
    | sign m =>
      change (runtimeOf O sgn).totalWeight .instruments w
        (QuantumComp.queryBind (spec := QuantumGame.spec Rt) (.sign m) E ℓ fun b ↦ c.translate (k b)) ρ = _
      erw [totalWeight_queryBind, totalWeight_queryBind]
      exact congrArg (_ + ·) (tsum_congr fun b ↦ ih b
        (((runtimeOf O sgn).queryStep (.sign m) E ℓ).posSemidef_branch_apply b hρ))
    | direct i =>
      refine (weight_tree c O sgn w C hw i E ℓ _ hρ).trans ?_
      erw [totalWeight_queryBind, tsum_eq_single () (fun b hb ↦ absurd (Subsingleton.elim b ()) hb)]
      exact congrArg (_ + ·) (ih () (((c.oracle O).queryStep i E ℓ).posSemidef_branch_apply () hρ))

theorem totalWeight_translate_callMacro {P : ℕ} (i : Fin P → I) (E : QReg)
    (ℓ : A ≃ reg P Rs i × E) {ρ : Matrix (A × O.D) (A × O.D) ℂ} (hρ : ρ.PosSemidef) :
    (runtimeOf O sgn).totalWeight .instruments w (c.translate (callMacro i E ℓ)) ρ =
      (c.oracle O).totalWeight .instruments (fun j ↦ translatedWeight c O w (.direct j))
        (serialPrefix Rs i P le_rfl) (callInput ℓ O.D ρ) := by
  erw [totalWeight_translate c O sgn w C hw _ hρ, callMacro_eq, totalWeight_embed,
    totalWeight_frameBlock]
  rfl

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
