module

public import Proof.Qrpm.Multi.AwardLayer
public import Proof.Qrpm.Multi.AwardSplit
public import Proof.Qrpm.Multi.Residual
public import Proof.Qrpm.Multi.Terminal
public import Proof.Qrpm.Assembly.JudgePaid

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open QuantumGame.Qrpm Paths Core GraphRuntime.Staged GraphRuntime.Staged.Pruning Spec Private
  StaticWave Stopped QuantumBridge _root_.Quantum _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
  _root_.Quantum.QuantumRuntime
open scoped ENNReal Classical

variable {M : Type} [Fintype M] [DecidableEq M] {n P : ℕ} (π : Equiv.Perm (X × Z))
  (p : Profile) (A : Fin n → Word) (w : @World p.params n) (us : Req → Mark M)
  (m₀ : Fin n → M) (b : Multi.Adversary n P Parallel.Rpm)

theorem paid_payoffₙ (o : Multi.Output n) : Cut.Payoff (paidₙ π p A w (∅,m₀) o) := by
  unfold paidₙ
  exact Cut.Payoff.instrument _ _ fun r ↦ payoff_retain_mul _ _ (by
    by_cases hr : r ∈ Shared.Won <;> simp [hr])

/-- Only the winning part outside live contact is charged to the tape bank. The other
part is the full weight on contact *after* the verifier. -/
theorem effect_le_paid_contact (o : Multi.Output n) (ρ : SubState (U × @Storeₙ p.params M n)) :
    letI := p.params
    letI : MeasurableSpace (Multi.Output n × Bool) := ⊤
    Keyed.effect (oracleₙ p m₀) (judgeₙ π p A w) Shared.Won o ρ ≤
      paidₙ π p A w (∅,m₀) o ρ + keepPay (oracleₙ p m₀) (judgeₙ π p A w o)
        (contactSetₙ π p A w) ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  unfold Keyed.effect
  erw [DSubInstrument.outcomeMeasure_apply _ _ MeasurableSpace.measurableSet_top]
  unfold paidₙ keepPay
  rw [← tsum_add]
  refine tsum_le_tsum fun r ↦ ?_
  by_cases hr : r ∈ Shared.Won
  · simp only [Set.indicator_of_mem hr, Pi.one_apply, mul_one]
    refine wt_le_split2 _ _ ?_ (((oracleₙ p m₀).run₂ .instruments (judgeₙ π p A w o)).post ρ r)
    ext x
    change (¬¬ x.2 ∈ contactSetₙ π p A w) ↔ x.2 ∈ contactSetₙ π p A w
    exact not_not
  · simp only [Set.indicator_of_notMem hr, mul_zero, zero_add]
    exact zero_le

/-- The public keys in the expanded game include the exposed surrogate bytes. -/
noncomputable def exposedKeys (p : Profile) (A : Fin n → Word) (w : @World p.params n) : Fin n → PK :=
  letI := p.params
  fun i ↦ (A i).toList ++ GraphLabels.rootBytes p (ys w i) ++ (Surrogates.nodes p (table w i)).flatten

theorem prunedWithₙ_le_paid_add (G : ∀ D : QReg, Keyed.Key n → Word → Set (D × @Storeₙ p.params M n))
    (ρ : SubState (U × @Storeₙ p.params M n)) :
    letI := p.params
    prunedWithₙ π p A w us m₀ b G ρ ≤
      awardValue (oracleₙ p m₀) w (issueAt π p A w us) G (paidₙ π p A w (∅,m₀)) π P
        (b (exposedKeys p A w)) ([],fun _ ↦ none) ρ +
        contactWithₙ π p A w us m₀ b (contactSetₙ π p A w) G ρ := by
  let _ := p.params
  let _ : MeasurableSpace (Multi.Output n × Bool) := ⊤
  exact pruned_le_awardsₙ id (oracleₙ p m₀) w (issueAt π p A w us) G (judgeₙ π p A w)
    Shared.Won (paidₙ π p A w (∅,m₀))
    (fun o ↦ keepPay (oracleₙ p m₀) (judgeₙ π p A w o) (contactSetₙ π p A w))
    (effect_le_paid_contact π p A w m₀) (userAt π p A w b) (fun _ ↦ none) ρ

end leanSphincs.QuantumGame.Multi.Qrpm
