module

public import Proof.Quantum.StaticWave.Interaction
public import Proof.Quantum.StaticWave.Partition

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open IPFunctor Stopped Private MeasureTheory _root_.Quantum _root_.Quantum.Sponge
  _root_.Quantum.QuantumRuntime _root_.Quantum.Xmss.Assembly _root_.Quantum.Xmss.Hybrid
open scoped ENNReal

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {S : Type} {D : S → Type} {M : Type} {A B C : QReg} {α β : Type}
  {good : LazyProg X Z S D → Prop} {I : Type} (ports : I → SpongePort)
  (R : QuantumRuntime (recHwSpec X Z S M)) (v : (s : S) → D s)
  (sg : Word → Answer (tmplSpec X Z S D M good))
  (G : ∀ A : QReg, Req → Word → Set (A × R.D))
  (F : α → SubState (B × R.D) → ℝ≥0∞)

/-- As in `pruned`, but the final effect can test the terminal oracle register as well
as the classical output. All projections still occur only on first requests. -/
noncomputable def award : {A : QReg} → IFreeM (SignTree (spec (wires ports X Z)))
    (QuantumComp₂.Leaf B α) A → Memo → SubState (A × R.D) → ℝ≥0∞
  | _, .pure ⟨rfl, a⟩, _, ρ => F a ρ
  | _, .liftBind (.prim o) k, t, ρ => ∑' b, award (k (ULift.up b)) t
      (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | _, .liftBind (.query (.direct i) E e) k, t, ρ => ∑' r, award (k (ULift.up r)) t
      ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)
  | A, .liftBind (.query (.sign m) E e) k, t, ρ =>
    match t m with
    | some w => ∑' r, award (k (ULift.up r)) t ((request R v sg m E e w).post ρ r)
    | none => avg fun w ↦ ∑' r, award (k (ULift.up r)) (Function.update t m (some w))
        ((request R v sg m E e w).post (retain (G A m w) ρ) r)

theorem award_payoff (h : ∀ a, Payoff (F a)) (x : QComp (spec (wires ports X Z)) A B α) (t : Memo) :
    Payoff (award ports R v sg G F x t) := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact h a
  | primBind A B o k ih =>
    exact Payoff.instrument ((LocalSig.Interp.instruments o).frame R.D)
      (fun b ↦ award ports R v sg G F (k b) t) (fun b ↦ ih b F h t)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact Payoff.instrument (R.queryStep (.inl (.inl (.inl (ports i)))) E e)
        (fun r ↦ award ports R v sg G F (k r) t) (fun r ↦ ih r F h t)
    | sign m =>
      have hh (w : Word) (t' : Memo) := Payoff.instrument (request R v sg m E e w)
        (fun r ↦ award ports R v sg G F (k r) t') (fun r ↦ ih r F h t')
      cases ht : t m with
      | some w =>
        convert hh w t using 1
        funext ρ
        erw [award.eq_4 ports R v sg G F A t ρ m E e (fun b ↦ k b.down), ht]
        rfl
      | none =>
        have hp := Payoff.average fun w ↦ (hh w (Function.update t m (some w))).restrict (G A m w)
        convert hp using 1
        funext ρ
        erw [award.eq_4 ports R v sg G F A t ρ m E e (fun b ↦ k b.down), ht]
        rfl

private theorem sum_pair {ι : Type} {f g j : ι → ℝ≥0∞} (h : ∀ i, f i ≤ g i + j i) :
    ∑' i, f i ≤ (∑' i, g i) + ∑' i, j i :=
  (tsum_le_tsum h).trans_eq tsum_add

theorem pruned_le_awards (suffix : α → QComp (recHwSpec X Z S M) B C β) [MeasurableSpace β]
    (W : Set β) (J : α → SubState (B × R.D) → ℝ≥0∞)
    (h : ∀ a ρ, (R.run₂ .instruments (suffix a)).outcomeMeasure ρ W ≤ F a ρ + J a ρ)
    (x : QComp (spec (wires ports X Z)) A B α) (t : Memo) (ρ : SubState (A × R.D)) :
    pruned ports R v sg suffix W G x t ρ ≤ award ports R v sg G F x t ρ + award ports R v sg G J x t ρ := by
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact h a ρ
  | primBind A B o k ih =>
    exact sum_pair fun b ↦ ih b F suffix J h t (((LocalSig.Interp.instruments o).frame R.D).post ρ b)
  | queryBind A B i E e k ih =>
    cases i with
    | direct i =>
      exact sum_pair fun r ↦ ih r F suffix J h t
        ((R.queryStep (.inl (.inl (.inl (ports i)))) E e).post ρ r)
    | sign m =>
      erw [pruned.eq_4 ports R v sg suffix W G A t ρ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G F A t ρ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G J A t ρ m E e (fun b ↦ k b.down)]
      cases t m with
      | some w =>
        exact sum_pair fun r ↦ ih r F suffix J h t ((request R v sg m E e w).post ρ r)
      | none =>
        rw [← avg_add]
        refine avg_mono fun w ↦ ?_
        exact sum_pair fun r ↦ ih r F suffix J h (Function.update t m (some w))
          ((request R v sg m E e w).post (retain (G A m w) ρ) r)

/-- Removing whole classical randomness branches is monotone for every nonnegative terminal effect.
This is not monotonicity in arbitrary nested quantum projections. -/
theorem award_thin (ok : Req → Word → Prop) (x : QComp (spec (wires ports X Z)) A B α)
    (t : Memo) (ρ : SubState (A × R.D)) (h : ∀ a, Payoff (F a)) :
    award ports R v sg (fun A m w ↦ {a | ok m w ∧ a ∈ G A m w}) F x t ρ ≤
    award ports R v sg G F x t ρ := by
  let G' := fun A m w ↦ {a | ok m w ∧ a ∈ G A m w}
  induction x using QuantumComp₂.inductionOn generalizing t with
  | pure A a => exact le_rfl
  | primBind A B o k ih =>
    exact tsum_le_tsum fun b ↦ ih b F t _ h
  | queryBind A B i E e k ih =>
    cases i with
    | direct i => exact tsum_le_tsum fun r ↦ ih r F t _ h
    | sign m =>
      erw [award.eq_4 ports R v sg G' F A t ρ m E e (fun b ↦ k b.down),
        award.eq_4 ports R v sg G F A t ρ m E e (fun b ↦ k b.down)]
      cases t m with
      | some w => exact tsum_le_tsum fun r ↦ ih r F t _ h
      | none =>
        refine avg_mono fun w ↦ ?_
        by_cases hw : ok m w
        · rw [show G' A m w = G A m w from Set.ext fun _ ↦ and_iff_right hw]
          exact tsum_le_tsum fun r ↦ ih r F _ _ h
        · have hp := Payoff.instrument (request R v sg m E e w)
            (fun r ↦ award ports R v sg G' F (k r) (Function.update t m (some w)))
            (fun r ↦ award_payoff ports R v sg G' F h (k r) _)
          refine (hp.le _).trans ?_
          rw [wt_retain, show G' A m w = ∅ from Set.ext fun _ ↦ by simp [G',hw]]
          simp [diagMass]

end leanSphincs.QuantumGame.StaticWave.Cut
