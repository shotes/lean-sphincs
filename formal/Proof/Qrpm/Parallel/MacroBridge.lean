module

public import Proof.Quantum.Parallel.Backward

@[expose] public section

namespace leanSphincs.QuantumGame.Parallel.Qrpm.Macro

open IPFunctor Stopped Private StaticWave _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop}
  {A B : QReg} {α : Type} (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Answer (tmplSpec X Z S D M good)) (sgn : Req → Resp)

/-- A sign-free prefix is not changed by the template's signing implementation. -/
theorem run₂_realizeT_template (x : QComp (QuantumGame.spec (spongeIn X Z)) A B α)
    (h : IFreeM.IsChargeBound x (charge signing) 0) :
    R.run₂ .instruments (realizeT v (template id sg x)) =
      (runtimeOf (Cut.directOf id R) sgn).run₂ .instruments x := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change R.run₂ .instruments (QuantumComp₂.pure a) = _
    rw [run₂_pure, run₂_pure]
    rfl
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    change R.run₂ .instruments (QuantumComp₂.primBind o fun b ↦
      realizeT v (template id sg (k b))) = _
    erw [run₂_primBind, run₂_primBind]
    exact congrArg _ (funext fun b ↦ ih b (h.2 (ULift.up b)))
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 h.1).elim
    | direct i =>
      change R.run₂ .instruments (QuantumComp₂.queryBind (.inl (.inl (.inl i))) E e fun b ↦
        realizeT v (template id sg (k b))) = _
      erw [run₂_queryBind, run₂_queryBind]
      exact congrArg _ (funext fun b ↦ ih b (h.2 (ULift.up b)))

variable (w : ∀ i, Matrix ((recHwSpec X Z S M).In i × R.D) ((recHwSpec X Z S M).In i × R.D) ℂ → ℝ≥0∞)

noncomputable def directWeight : ∀ i, Matrix ((QuantumGame.spec (spongeIn X Z)).In i × R.D)
    ((QuantumGame.spec (spongeIn X Z)).In i × R.D) ℂ → ℝ≥0∞
  | .direct i => w (.inl (.inl (.inl i)))
  | .sign _ => fun _ ↦ 0

/-- The weight is pulled back to the three sponge ports before scheduling. -/
theorem totalWeight_realizeT_template (x : QComp (QuantumGame.spec (spongeIn X Z)) A B α)
    (h : IFreeM.IsChargeBound x (charge signing) 0) (ρ : Matrix (A × R.D) (A × R.D) ℂ) :
    R.totalWeight .instruments w (realizeT v (template id sg x)) ρ =
      (runtimeOf (Cut.directOf id R) sgn).totalWeight .instruments (directWeight R w) x ρ := by
  induction x using QuantumComp₂.inductionOn with
  | pure A a =>
    change R.totalWeight .instruments w (QuantumComp₂.pure (A := A) a) ρ = _
    erw [QuantumComp₂.pure, IPFunctor.FreeM₂.pure, totalWeight_pure]
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    change R.totalWeight .instruments w (QuantumComp₂.primBind o fun b ↦
      realizeT v (template id sg (k b))) ρ = _
    erw [totalWeight_primBind, totalWeight_primBind]
    exact tsum_congr fun b ↦ ih b (h.2 (ULift.up b)) _
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at h
    cases i with
    | sign m => exact (Nat.not_succ_le_zero 0 h.1).elim
    | direct i =>
      change R.totalWeight .instruments w (QuantumComp₂.queryBind (.inl (.inl (.inl i))) E e fun b ↦
        realizeT v (template id sg (k b))) ρ = _
      erw [totalWeight_queryBind, totalWeight_queryBind]
      exact congrArg (_ + ·) (tsum_congr fun b ↦ ih b (h.2 (ULift.up b)) _)

end leanSphincs.QuantumGame.Parallel.Qrpm.Macro
