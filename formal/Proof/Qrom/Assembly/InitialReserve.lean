module

public import Proof.Qrom.Assembly.Predicted
public import Proof.Quantum.Games.Restriction
public import Proof.Quantum.StaticWave.WotsBound
public import Proof.Quantum.Curves.Static

@[expose] public section

namespace leanSphincs.QuantumGame.Qrom.Assembly.Staged

open Spec Security QuantumBridge StaticWave StaticWave.Cut _root_.Quantum.Qrom
  leanSphincs.Quantum.Selection
open scoped ENNReal Classical

noncomputable def chargeH (p : Profile) (q : ℕ) := (Curves.Qrom.budget p q).fresh + (2^30 : ℝ≥0∞)⁻¹

theorem chargeH_le (p : Profile) (q : ℕ) :
    chargeH p q ^ 2 + ((2 : ℝ≥0∞)^73)⁻¹ ≤ (Curves.Qrom.budget p q).event := by
  let l := Curves.Qrom.budget p q
  have h : l.selection ≤ l.classical + l.linear := by
    refine le_trans ?_ le_self_add
    unfold Stopped.CostLedger.classical
    refine le_trans ?_ le_self_add
    exact (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans
      (pow_le_pow_left' ((Compare.root_mono le_self_add).trans le_self_add) 2)
  refine add_le_add (pow_le_pow_left' (add_le_add le_self_add ?_) 2) ?_
  · refine le_trans ?_ (Compare.root_mono h)
    change (2 ^ 30 : ℝ≥0∞)⁻¹ ≤ ((2 ^ 58)⁻¹) ^ (2⁻¹ : ℝ)
    rw [Curves.root_inv_pow 29]
    ennreal_num
  · change (2 ^ 73 : ℝ≥0∞)⁻¹ ≤ (2 ^ 70)⁻¹
    ennreal_num

theorem initial_chargeH (p : Profile) (q : ℕ) (w : ℝ≥0∞) :
    letI := p.params
    reserve 0 (forecast (fun d ↦ 6 * rateH d) 0 p.limit * w) w (2^12 + q)
      ((2^44)⁻¹ + p.limit * (2^57)⁻¹) ≤ chargeH p q * w ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  have hf := Curves.Qrom.freshRate_le p (Curves.stream_le p (n := p.limit) le_rfl)
  have hq := Curves.Qrom.fresh_le p q (Curves.stream_le p (n := p.limit) le_rfl)
  have hp : p.limit ≤ 2^26 := by cases p <;> decide
  have hc : ((p.limit : ℝ≥0∞) ≤ 2^26) := by exact_mod_cast hp
  have hk : (2 : ℝ≥0∞)^12 * (4 / 2^80) + ((2^44)⁻¹ + 2^26 * (2^57)⁻¹) ≤ (2^30)⁻¹ := by
    ennreal_num
  unfold reserve rateH chargeH
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add, forecast_rate,
    ENNReal.mul_rpow_of_nonneg _ w (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc, ← add_mul,
    add_mul (2 ^ 12 : ℝ≥0∞), add_comm ((2 : ℝ≥0∞)^12 * _), add_assoc]
  exact mul_le_mul_left (add_le_add hq ((add_le_add (mul_le_mul_right hf _)
    (add_le_add le_rfl (mul_le_mul_left hc _))).trans hk)) _

section sectors

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [Nonempty B]
  (T : Finset D) (expand : (↥T → B) → D → B)
  (he : ∀ f (z : ↥T), expand f z = f z)

include he in
theorem sector_bad (bad : (D → B) → Prop)
    (hb : ∀ f g, (∀ z ∈ T, f z = g z) → (bad f ↔ bad g)) :
    avg (fun t ↦ flag (bad (expand t))) = avg fun F ↦ flag (bad F) := by
  rw [← avg_restrict (⟨Subtype.val,Subtype.val_injective⟩ : ↥T ↪ D) (fun t ↦ flag (bad (expand t)))]
  exact avg_congr fun F ↦ congrArg flag (propext (hb _ _ fun z hz ↦ he _ ⟨z,hz⟩))

end sectors

theorem sum_weighted {ι : Type} [Fintype ι] [Nonempty ι] {f w : ι → ℝ≥0∞}
    {t : ι → Prop} {b c : ℝ≥0∞} (hw : ∀ i, w i ≤ (Fintype.card ι : ℝ≥0∞)⁻¹)
    (hf : ∀ i, f i ≤ w i) (ht : ∀ i, t i → f i ^ (2⁻¹ : ℝ) ≤ b * w i ^ (2⁻¹ : ℝ))
    (hc : avg (fun i ↦ flag (¬t i)) ≤ c) : (∑' i, f i) ≤ b ^ 2 + c := by
  refine le_trans (b := avg (fun i ↦ b^2 + flag (¬t i))) ?_ ?_
  · rw [avg, Finset.mul_sum, tsum_fintype]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : t i
    · rw [flag_false (not_not.mpr hi), add_zero, mul_comm]
      refine (Curves.le_sq_of_root_le (ht i hi)).trans ?_
      rw [mul_pow, Stopped.Grades.sq_rpow_inv_two]
      exact mul_le_mul_right (hw i) _
    · rw [flag_true hi, mul_add, mul_one]
      exact (hf i).trans ((hw i).trans le_add_self)
  · rw [avg_add, avg_const]; exact add_le_add le_rfl hc

theorem committed_average (p : Profile) :
    letI := p.params
    ∀ A data (expand : (Commit.TrialAddr A data → DigestResponse) → Digests),
      (∀ f (z : Commit.TrialAddr A data), expand f z = f z) →
      avg (fun t ↦ flag (¬Commit.Committed A data (xorTable (expand t)))) ≤ ((2 : ℝ≥0∞)^73)⁻¹ := by
  let _ := p.params
  let _ := SampleableType.ofFintype Digests
  intro A d expand he
  rw [sector_bad (Commit.trialAddrs A d) expand he (fun F ↦ ¬Commit.Committed A d (xorTable F))
    (fun _ _ h ↦ not_congr (Commit.committed_congr_xor A d h)), Wots.avg_flag_eq_prob]
  exact Commit.prob_not_committed_xor_profile p A d

end leanSphincs.QuantumGame.Qrom.Assembly.Staged
