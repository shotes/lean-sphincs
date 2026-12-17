module

public import Proof.Quantum.StaticWave.Payoff

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (suffix : α → QComp (recHwSpec X Z S M) B C β)
  [MeasurableSpace β] (W : Set β) (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (hW : MeasurableSet W)

include hW in
theorem pruned_payoff (x : QComp (spec (wires ports X Z)) A B α) (t : Memo) :
    Payoff (pruned ports R v sg suffix W G x t) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a =>
    exact Payoff.outcome (R.run₂ .instruments (suffix a)) hW
  | primBind A B o k ih =>
    exact Payoff.instrument ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ pruned ports R v sg suffix W G (k b) t) (fun b ↦ ih b suffix t)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact Payoff.instrument (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ pruned ports R v sg suffix W G (k r) t) (fun r ↦ ih r suffix t)
    | sign m =>
      have h (w : Word) (t' : Memo) := Payoff.instrument (request R v sg m E e w)
        (fun r ↦ pruned ports R v sg suffix W G (k r) t') (fun r ↦ ih r suffix t')
      cases ht : t m with
      | some w =>
        convert h w t using 1
        funext ρ
        erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e (fun b ↦ k b.down), ht]
        rfl
      | none =>
        have hp := Payoff.average fun w ↦ (h w (Function.update t m (some w))).restrict (G A m w)
        convert hp using 1
        funext ρ
        erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e (fun b ↦ k b.down), ht]
        rfl

end leanSphincs.QuantumGame.StaticWave.Cut
