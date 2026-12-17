module

public import Proof.Quantum.Curves.Rates
public import Proof.Quantum.StaticWave.Prices
public import Proof.Quantum.Expectation.Certified

@[expose] public section

namespace leanSphincs.QuantumGame.Curves

open Spec Stopped StaticWave StaticWave.Wots leanSphincs.Quantum
open scoped ENNReal

/-- No second factor for the stopping probability: `price` already includes landing. -/
theorem stream_le (p : Profile) {n : ℕ} (hn : n ≤ p.limit) :
    @Expectation.streamPrice p.params n ≤ priceBound p := by
  cases p with
  | standard => exact Expectation.streamPrice_standard_le_of_le hn
  | automated => exact Expectation.streamPrice_automated_le_of_le hn

theorem stopped_le (p : Profile) (G : Private.Hash) (P : Private.Word) (T : Private.Table)
    {Y W : Type} [Fintype Y] [Nonempty Y] {c : ℕ} (proj : Y → HashOutput)
    (hb : Balanced proj c) (f : Digest.Cell → Y) (a : Policy Digest.Cell Y (Digest.View p) W)
    (w : W) (n : ℕ) (hn : n ≤ p.limit) :
    (Digest.engine p G P T proj).run a (fun s _ ↦ @Security.ForsPrice.price p.params s.seen)
      n (start f) w ≤ priceBound p :=
  (Digest.price p G P T proj f hb a w n hn).trans (stream_le p le_rfl)

/-- After the regular comparisons but before adding the two actual bad-table
probabilities. Static errors share a single amplitude slot in `total`. -/
noncomputable def beforeStatic (l : CostLedger) (extra : ℝ≥0∞) : ℝ≥0∞ :=
  (l.event ^ (2⁻¹ : ℝ) + l.hidden + l.reads + l.scan + l.comparisons) ^ 2 + extra

theorem add_static (l : CostLedger) {extra w r : ℝ≥0∞} (h : extra + w + r ≤ l.bad) :
    beforeStatic l extra + w + r ≤ l.total := by
  unfold beforeStatic CostLedger.total
  rw [add_assoc, add_assoc, ← add_assoc extra]
  refine le_trans (add_le_add le_rfl h) ?_
  generalize l.event ^ (2⁻¹ : ℝ) + l.hidden + l.reads + l.scan + l.comparisons = x
  exact le_sq_of_root_le (root_sq_add_le x _)

theorem inv_two_pow_le {m n : ℕ} (h : m ≤ n) : ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ (2 ^ m)⁻¹ :=
  ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) h)

theorem windowLoss_le (p : Profile) : windowLoss p ≤ (2 ^ 73)⁻¹ := by
  cases p
  · exact inv_two_pow_le (by norm_num)
  · exact zero_le

theorem qromWotsLoss_le (p : Profile) : qromWotsLoss p ≤ (2 ^ 73)⁻¹ := by
  cases p <;> exact inv_two_pow_le (by norm_num)

theorem qrpmWotsLoss_le (p : Profile) : qrpmWotsLoss p ≤ (2 ^ 50)⁻¹ := by
  cases p <;> simp only [qrpmWotsLoss] <;>
    exact (add_le_add (inv_two_pow_le (show 51 ≤ _ by norm_num))
      (inv_two_pow_le (show 51 ≤ 440 by norm_num))).trans (by ennreal_num)

theorem qrom_static (p : Profile) (q : ℕ) :
    beforeStatic (Qrom.budget p q) ((2 ^ 71)⁻¹) + qromWotsLoss p + windowLoss p ≤
      (Qrom.budget p q).total := by
  apply add_static
  change _ ≤ ((2 : ℝ≥0∞) ^ 70)⁻¹
  exact (add_le_add (add_le_add le_rfl (qromWotsLoss_le p)) (windowLoss_le p)).trans
    (by ennreal_num)

theorem qrpm_static (p : Profile) (q : ℕ) :
    beforeStatic (Qrpm.budget p q) ((2 ^ 48)⁻¹) + qrpmWotsLoss p + windowLoss p ≤
      (Qrpm.budget p q).total := by
  apply add_static
  change _ ≤ ((2 : ℝ≥0∞) ^ 46)⁻¹
  exact (add_le_add (add_le_add le_rfl (qrpmWotsLoss_le p)) (windowLoss_le p)).trans
    (by ennreal_num)

end leanSphincs.QuantumGame.Curves
