module

public import Proof.Quantum.Truncation.Bytes

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Quantum.Truncation

open Seeded

variable [Params] [ShakeTable]

/-- A disagreement on any message or an exhausted search. The existential quantifier is
inside the event: even adaptively chosen, repeated messages cost no further union factor. -/
def SignerBad (f : QueryImpl HashSpec Id) (sk : SecretKey) (L : ℕ) : Prop :=
  ∃ m, (evalWithAnswerFn f (analysisSign L sk m : OracleComp HashSpec (Option Signature)) ≠
    evalWithAnswerFn f (Seeded.sign sk m : OracleComp HashSpec (Option Signature))) ∨
    evalWithAnswerFn f (Seeded.sign sk m : OracleComp HashSpec (Option Signature)) = none

theorem SignerBad.not_good {f : QueryImpl HashSpec Id} {sk : SecretKey} {L : ℕ}
    (hL : L ≤ digestAttemptLimit) (h : SignerBad f sk L) : ¬GoodTable f sk L := by
  obtain ⟨m, hm | hm⟩ := h
  · exact fun hg ↦ hm (eval_analysisSign_eq_sign hL hg m)
  · intro hg
    have hs := eval_sign_isSome_of_good hL hg m
    rw [hm] at hs
    contradiction

/-- Two static charges, over a common draw. In particular the key, including its root,
may depend on that draw. No independence assumption between the two searches. -/
theorem prob_signerBad_le {Ω : Type} (draw : ProbComp Ω) (f : Ω → QueryImpl HashSpec Id)
    (sk : Ω → SecretKey) {L : ℕ} (hL : L ≤ digestAttemptLimit) {w r : ℝ≥0∞}
    (hw : Pr{let i ← draw}[¬Selection.WotsGood (f i) (sk i).parameter (sk i).seed] ≤ w)
    (hr : Pr{let i ← draw}[¬WindowsGood (f i) (sk i).parameter (sk i).root L] ≤ r) :
    Pr{let i ← draw}[SignerBad (f i) (sk i) L] ≤ w + r := by
  refine le_trans ?_ ((prEvent_or_le draw _ _).trans (add_le_add hw hr))
  refine prEvent_mono draw _ _ fun i h ↦ ?_
  exact not_and_or.mp fun he ↦ h.not_good hL ⟨he.1, he.2⟩

end leanSphincs.Quantum.Truncation

end
