module

public import Proof.Qrpm.Multi.Layer

@[expose] public section

/-!
# The keyed award as a valuation of the source tree

The keyed award (`Keyed.award`) of the tagged simulated serial expansion, with an arbitrary
terminal effect `F : Output n → SubState (U × R.D) → ℝ≥0∞` on the logged output and the terminal
state, in place of the outcome measure of a suffix. It has the same one-step equations as the
pruned valuation `value` (`awardValue_unfolds`): the same layer map `layerOf` and the same keyed
request `keyedIss`, whenever every `F o` is a payoff.

* `award_signFree_bind`: the keyed award passes through a prefix without signing request at the
  post-state of the prefix against the direct steps, whatever the tagged signers.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.QuantumRuntime _root_.Quantum.Sponge _root_.Quantum.Xmss.Hybrid
  _root_.Quantum.Xmss.Assembly Private
open Stopped (Answer wires)
open StaticWave.Cut (Payoff)
open leanSphincs.QuantumGame.Qrpm.Core (simCompiler)
open leanSphincs.QuantumGame.Parallel (reg)
open Shared (Ctx logLeafₙ keyedIss)

section signFree

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ}
  (ports : I → SpongePort) (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))
  (F : Output n → SubState (U × R.D) → ℝ≥0∞)

/-- **The keyed award through a prefix without signing request**: the same log and memo, the
continuation at the post-state of the prefix against the direct steps, for every vector of
tagged signers. -/
theorem award_signFree_bind (hF : ∀ o, Payoff (F o)) (sgn : Fin n → Req → Resp) {A B : QReg}
    (y : QComp (taggedSpec n (wires ports X Z)) A B Unit)
    (hy : IFreeM.IsChargeBound y (charge signing) 0)
    (g : Unit → QComp (taggedSpec n (wires ports X Z)) B U (Forgery n)) (l : Log n)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.award ports R v sg G F (logSigns logLeafₙ (QuantumComp₂.bind y g) l) t ρ =
      Keyed.award ports R v sg G F (logSigns logLeafₙ (g ()) l) t
        (((runtimeOf (StaticWave.Cut.directOf ports R) sgn).run₂ .instruments y).post ρ ()) := by
  have pay := Keyed.award_payoff ports R v sg G F hF (logSigns logLeafₙ (g ()) l) t
  induction y using QuantumComp₂.inductionOn with
  | pure A a =>
    cases a
    refine congrArg _ (SubState.ext ?_)
    erw [run₂_pure, DSubInstrument.matrix_post, SubInstrument.branch_pure_self]
    rfl
  | primBind A B o k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    change (∑' b, Keyed.award ports R v sg G F
      (logSigns logLeafₙ (QuantumComp₂.bind (k b) g) l) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)) = _
    refine (tsum_congr fun b ↦ ih b (hy.2 (ULift.up b)) g _ pay).trans ?_
    refine (pay.weight.bind ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ (runtimeOf (StaticWave.Cut.directOf ports R) sgn).run₂ .instruments (k b)) ()
        ρ).symm.trans ?_
    refine congrArg _ (SubState.ext ?_)
    rw [run₂_primBind]
    rfl
  | queryBind A B i E e k ih =>
    erw [IFreeM.isChargeBound_liftBind_iff] at hy
    cases i with
    | sign u m => exact (Nat.not_succ_le_zero 0 hy.1).elim
    | direct i =>
      change (∑' r, Keyed.award ports R v sg G F
        (logSigns logLeafₙ (QuantumComp₂.bind (k r) g) l) t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)) = _
      refine (tsum_congr fun r ↦ ih r (hy.2 (ULift.up r)) g _ pay).trans ?_
      refine (pay.weight.bind (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ (runtimeOf (StaticWave.Cut.directOf ports R) sgn).run₂ .instruments (k r)) ()
          ρ).symm.trans ?_
      refine congrArg _ (SubState.ext ?_)
      rw [run₂_queryBind]
      rfl

end signFree

section value

variable {X Z : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup Z] {S : Type} {D : S → Type} {M : Type} {good : LazyProg X Z S D → Prop} {n : ℕ}
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))
  (F : Output n → SubState (U × R.D) → ℝ≥0∞)

/-- **The award valuation**: the keyed award with terminal effect `F` of the tagged simulated
serial expansion, after the log `c.1` and at the memo `c.2`. -/
noncomputable def awardValue (π : Equiv.Perm (X × Z)) (P : ℕ) {A : QReg}
    (x : SourceTree n (reg P (rpmReg (X × Z))) (QuantumComp₂.Leaf U (Forgery n)) A)
    (c : Ctx n) (ρ : SubState (A × R.D)) : ℝ≥0∞ :=
  Keyed.award id R v sg G F
    (logSigns logLeafₙ (Compile.translate (simCompiler π) (expand x)) c.1) c.2 ρ

/-- **The one-step equations of the award valuation**, for any terminal effect that is a
payoff. -/
theorem awardValue_unfolds (hF : ∀ o, Payoff (F o)) (π : Equiv.Perm (X × Z)) (P : ℕ) :
    Unfolds (awardValue R v sg G F π P) (layerOf R π P) (keyedIss R v sg G) where
  prim o k c ρ := rfl
  direct b E e k c ρ := by
    have hx := translate_expand_direct (n := n) (simCompiler π) b E e fun r ↦ k (ULift.up r)
    refine (congrArg (fun y ↦ Keyed.award id R v sg G F (logSigns logLeafₙ y c.1) c.2 ρ)
      hx).trans ?_
    rw [layerOf_eq R π (fun _ _ ↦ none)]
    exact award_signFree_bind id R v sg G F hF (fun _ _ ↦ none) _
      (compiledMacro_charge_signing _ b E e) _ c.1 c.2 ρ
  sign u m E e k c ρ := by
    unfold awardValue keyedIss Multi.keyedIssue
    erw [Keyed.award.eq_4 id R v sg G F _ c.2 ρ u m E e
      (fun r ↦ logSigns logLeafₙ (Compile.translate (simCompiler π) (expand (k r)))
        (c.1 ++ [(u, m, r.down)]))]
    cases c.2 (u, m) <;> rfl
  payoff x c := Keyed.award_payoff id R v sg G F hF _ c.2

end value

end leanSphincs.QuantumGame.Multi.Qrpm
