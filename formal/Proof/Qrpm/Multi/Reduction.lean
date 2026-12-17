module

public import Proof.Qrpm.Multi.DecoupleLedger
public import Proof.Qrpm.Multi.GraphLaw
public import Proof.Qrpm.Multi.Ledger
public import Proof.Qrpm.Multi.Instances

@[expose] public section

namespace leanSphincs.QuantumGame.Multi.Qrpm

open Spec QuantumBridge Curves
open scoped ENNReal

variable (p : Profile) {n B P q : ℕ}

/-- The credit needed after the physical cut, including the exact adaptive forecast. -/
noncomputable def residual (n B P q : ℕ) : ℝ≥0∞ :=
  bankRow p n B P q (forecastPrice p n B) + sectorRow p n + contactRow p n B P q + cutRow p n B P q

/-- The global payoff uses one switch per primitive and one monitored forest for all users.
No work guard, lower bound on the population or cap on the depth is needed at the public game. -/
theorem public_forecast {a : Adversary n P Parallel.Rpm} (ha : Capped a q B p.limit)
    (h : 0 < n → n ≤ 2^40 → P * q ≤ 2^151 → ∀ b : Adversary n P Parallel.Rpm,
      Capped b q B p.limit → monitoredJ p b ^ (2⁻¹ : ℝ) ≤
        residual p n B P q + groupedRow p n B P q + projectionRow p n) :
    rpmWin p a ≤ min 1 (amendedRaw p n B P q (forecastPrice p n B)) := by
  have h1 : rpmWin p a ≤ 1 := by
    rw [rpmWin_eq, permutationWin]
    exact avg_le fun _ ↦ avg_le fun _ ↦ winOf_le_one _ _ _
  refine le_min h1 (le_rawAt p (forecastPrice_le_certPrice p n B) h1 ?_ ?_)
  · rintro rfl
    exact sampledWin_zero_users _ _ _ _
  intro h0 hn hw
  have hm := h h0 hn hw _ ⟨Ranked.bounded_forgetₙ p ha.bound, ha.total⟩
  have hstatic := (ENNReal.rpow_le_rpow (privateWin_le_monitored p a)
      (show (0 : ℝ) ≤ 2⁻¹ by norm_num)).trans (root_add_le _ _)
  refine (decouple_row p ha).trans ((add_le_add (hstatic.trans (add_le_add hm le_rfl)) le_rfl).trans_eq ?_)
  unfold ledger residual staticRow roundBound
  ac_rfl

end leanSphincs.QuantumGame.Multi.Qrpm
