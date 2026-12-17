module

public import Proof.Quantum.Multi.Award

@[expose] public section

/-!
# Splitting the keyed pruned game into two keyed awards

The keyed analogue of `Cut.pruned_le_awards`: when the actual output effect is pointwise at most
`F + J`, the keyed pruned game is at most the sum of the two keyed awards, with the same keyed
memo, the same projections on first requests of each key `(u, m)` and the same repeats
(`pruned_le_awardsₙ`). `award_le_awardsₙ` is the same split for any terminal effect.
-/

open IPFunctor
open scoped ENNReal

namespace leanSphincs.QuantumGame.Multi.Qrpm

open _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly
  _root_.Quantum.Xmss.Hybrid StaticWave Private
open Stopped (Answer wires)
open StaticWave.Cut (retain)

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} {n : ℕ} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Fin n → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Keyed.Key n → Word → Set (A × R.D))

private theorem sum_pair {ι : Type} {f g j : ι → ℝ≥0∞} (h : ∀ i, f i ≤ g i + j i) :
    ∑' i, f i ≤ (∑' i, g i) + ∑' i, j i :=
  (tsum_le_tsum h).trans_eq tsum_add

/-- A terminal effect below `F + J` gives a keyed award below the two keyed awards. -/
theorem award_le_awardsₙ (E F J : α → SubState (B × R.D) → ℝ≥0∞)
    (h : ∀ a ρ, E a ρ ≤ F a ρ + J a ρ) (x : QComp (taggedSpec n (wires ports X Z)) A B α)
    (t : Keyed.Memo (Keyed.Key n)) (ρ : SubState (A × R.D)) :
    Keyed.award ports R v sg G E x t ρ ≤
      Keyed.award ports R v sg G F x t ρ + Keyed.award ports R v sg G J x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact h a ρ
  | primBind A B o k ih =>
    exact sum_pair fun b ↦ ih b E F J h t (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | queryBind A B i E' e k ih =>
    cases i with
    | direct i =>
      exact sum_pair fun r ↦ ih r E F J h t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E' e).post ρ r)
    | sign u m =>
      erw [Keyed.award.eq_4 ports R v sg G E A t ρ u m E' e (fun b ↦ k b.down),
        Keyed.award.eq_4 ports R v sg G F A t ρ u m E' e (fun b ↦ k b.down),
        Keyed.award.eq_4 ports R v sg G J A t ρ u m E' e (fun b ↦ k b.down)]
      cases t (u, m) with
      | some w =>
        exact sum_pair fun r ↦ ih r E F J h t ((Keyed.request R v sg u m E' e w).post ρ r)
      | none =>
        rw [← avg_add]
        refine avg_mono fun w ↦ ?_
        exact sum_pair fun r ↦ ih r E F J h (Function.update t (u, m) (some w))
          ((Keyed.request R v sg u m E' e w).post (retain (G A (u, m) w) ρ) r)

/-- **The keyed pruned game is at most two keyed awards**, when the actual output effect of the
suffix is pointwise at most `F + J`. -/
theorem pruned_le_awardsₙ (suffix : α → QComp (recHwSpec X Z S M) B C β) [MeasurableSpace β]
    (W : Set β) (F J : α → SubState (B × R.D) → ℝ≥0∞)
    (h : ∀ a ρ, Keyed.effect R suffix W a ρ ≤ F a ρ + J a ρ)
    (x : QComp (taggedSpec n (wires ports X Z)) A B α) (t : Keyed.Memo (Keyed.Key n))
    (ρ : SubState (A × R.D)) :
    Keyed.pruned ports R v sg suffix W G x t ρ ≤
      Keyed.award ports R v sg G F x t ρ + Keyed.award ports R v sg G J x t ρ := by
  rw [Keyed.pruned_award]
  exact award_le_awardsₙ ports R v sg G _ F J h x t ρ

end leanSphincs.QuantumGame.Multi.Qrpm
