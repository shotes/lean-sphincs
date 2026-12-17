module

public import Proof.Qrpm.Assembly.RoomExposure

@[expose] public section

/-!
# The QRPM aggregate numeric ledger

Scalar arithmetic only; nothing here is a statement about a game.

* `initial_room_reserve`: the QRPM analogue of `Qrom.Assembly.Staged.initial_chargeH`. At the
  actual room size `T = 2^79 + (2^79 - 1)`, the initial reserve with `2^12 + 6 q` fresh calls and
  fixed amplitude `2^-42 + p.limit · 2^-60` is at most `((budget p q).fresh + 2^-33) √w`
  (`forecast_room_root`, `fresh_room_le`): `4096 · 4 / 2^80 + 2^-42 + 2^26 · 2^-60 ≤ 2^-33`.
* `shadow_prior_root_le`: `√(p.limit · priorRate (108 q + 2^53) (limit p)) ≤ 12 q / 2^80 + 2^-35 +
  2^-35`, by `√(a + b) ≤ √a + √b`, AM-GM `108 s L q / 2^160 ≤ 2 (12 q / 2^80) 2^-35` and
  `s L 2^53 / 2^160 ≤ 2^-70`, from `p.limit · limit p ≤ 2^37`.
* `shadow_event_root_le`: a mass `W ≤ (fresh + 2^-33)^2 + 2^-61 + (12 q / 2^80 + 2^-42 +
  √(p.limit · priorRate (108 q + 2^53) (limit p)))^2` has `√W ≤ √(budget p q).event + 24 q / 2^80`,
  for every `q`; the constants `2^-30 + 2^-33 + 2 · 2^-35 + 2^-42` fit under the selection
  amplitude `2^-28` of the event.
-/

open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Room

open Spec StaticWave StaticWave.Cut Event

/-- **The initial QRPM reserve** at the actual room size, with `2^12 + 6 q` fresh calls. -/
theorem initial_room_reserve (p : Profile) (q : ℕ) (w : ℝ≥0∞) :
    letI := p.params
    reserve 0 (forecast (fun d ↦ 6 * qrpmRate (2^79 + (2^79 - 1)) d) 0 p.limit * w) w
      (2^12 + 6 * q) ((2^42)⁻¹ + p.limit * (2^60)⁻¹) ≤
      ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹) * w ^ (2⁻¹ : ℝ) := by
  let _ := p.params
  have hT : 2^79 + (2^79 - 1) ≤ 2^80 := by norm_num
  have hf := forecast_room_root p hT (le_refl p.limit)
  have hq := fresh_room_le p q hT (le_refl p.limit)
  have hc : (p.limit : ℝ≥0∞) ≤ 2^26 := by
    exact_mod_cast (show p.limit ≤ 2^26 by cases p <;> decide)
  have hk : (2 : ℝ≥0∞)^12 * (4 / 2^80) + ((2^42)⁻¹ + 2^26 * (2^60)⁻¹) ≤ (2^33)⁻¹ := by
    ennreal_num
  unfold reserve
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), zero_add,
    ENNReal.mul_rpow_of_nonneg _ w (by norm_num : (0 : ℝ) ≤ 2⁻¹), ← mul_assoc, ← add_mul,
    add_mul (2 ^ 12 : ℝ≥0∞), add_comm ((2 : ℝ≥0∞)^12 * _), add_assoc]
  exact mul_le_mul_left (add_le_add hq ((add_le_add (mul_le_mul_right hf _)
    (add_le_add le_rfl (mul_le_mul_left hc _))).trans hk)) _

/-- `2 x y ≤ (x + y)^2`. -/
theorem two_mul_le_add_sq (x y : ℝ≥0∞) : 2 * x * y ≤ (x + y) ^ 2 := by
  rw [add_pow_two]
  exact le_add_self.trans le_self_add

/-- `2^a 2^-(a + c) = 2^-c`. -/
theorem two_pow_mul_inv_pow (a c : ℕ) : (2 : ℝ≥0∞)^a * (2^(a + c))⁻¹ = (2^c)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]

/-- **The prior amplitude of the shadow ledger**: AM-GM against `12 q / 2^80`. -/
theorem shadow_prior_root_le (p : Profile) (q : ℕ) :
    ((p.limit : ℝ≥0∞) * Stopped.Grades.priorRate (108 * q + 2^53) (Stopped.limit p)) ^ (2⁻¹ : ℝ) ≤
      (12 * q / 2^80 + (2^35)⁻¹) + (2^35)⁻¹ := by
  have hsL : (p.limit : ℝ≥0∞) * (Stopped.limit p : ℝ≥0∞) ≤ 2^37 := by
    exact_mod_cast (show p.limit * Stopped.limit p ≤ 2^37 by cases p <;> decide)
  unfold Stopped.Grades.priorRate
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : (p.limit : ℝ≥0∞) * ((108 * q + 2^53) * (Stopped.limit p) / 2^160) =
      q * ((p.limit * Stopped.limit p) * 108 * (2^160)⁻¹) +
        (p.limit * Stopped.limit p) * (2^53 * (2^(53 + 107))⁻¹) := by
    simp only [div_eq_mul_inv]; ring
  rw [he, two_pow_mul_inv_pow]
  refine (Curves.root_add_le _ _).trans
    (add_le_add (Curves.root_le_of_le_sq ?_) (Curves.root_le_of_le_sq ?_))
  · calc _ ≤ (q : ℝ≥0∞) * (2^37 * 108 * (2^160)⁻¹) := by gcongr
      _ ≤ q * (2 * 12 * (2^80)⁻¹ * (2^35)⁻¹) := mul_le_mul_right (by ennreal_num) _
      _ = 2 * (12 * q / 2^80) * (2^35)⁻¹ := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := two_mul_le_add_sq _ _
  · calc _ ≤ (2 : ℝ≥0∞)^37 * (2^107)⁻¹ := by gcongr
      _ ≤ _ := by ennreal_num

/-- The event amplitude of the QRPM budget is at least `fresh + 2^-28`. -/
theorem fresh_add_le_event_root (p : Profile) (q : ℕ) :
    (Curves.Qrpm.budget p q).fresh + (2^28)⁻¹ ≤
      (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) := by
  let l := Curves.Qrpm.budget p q
  have h : l.selection ≤ l.classical + l.linear := by
    refine le_trans ?_ le_self_add
    unfold Stopped.CostLedger.classical
    refine le_trans ?_ le_self_add
    exact (Stopped.Grades.sq_rpow_inv_two _).symm.le.trans
      (pow_le_pow_left' ((Compare.root_mono le_self_add).trans le_self_add) 2)
  have hs : (2^28 : ℝ≥0∞)⁻¹ ≤ (l.classical + l.linear) ^ (2⁻¹ : ℝ) := by
    refine le_trans ?_ (Compare.root_mono h)
    change (2 ^ 28 : ℝ≥0∞)⁻¹ ≤ ((2 ^ 56)⁻¹) ^ (2⁻¹ : ℝ)
    rw [Curves.root_inv_pow 28]
  calc l.fresh + (2^28)⁻¹ ≤ l.fresh + l.verifier + (l.classical + l.linear) ^ (2⁻¹ : ℝ) := by
        rw [add_assoc]; exact add_le_add le_rfl (hs.trans le_add_self)
    _ = ((l.fresh + l.verifier + (l.classical + l.linear) ^ (2⁻¹ : ℝ)) ^ 2) ^ (2⁻¹ : ℝ) :=
        (Stopped.Grades.rpow_inv_two_sq _).symm
    _ ≤ l.event ^ (2⁻¹ : ℝ) := Compare.root_mono le_self_add

/-- **The QRPM aggregate numeric ledger**: the shadow mass fits under the event amplitude of the
QRPM budget plus `24 q / 2^80`. -/
theorem shadow_event_root_le (p : Profile) (q : ℕ) {W : ℝ≥0∞}
    (hW : W ≤ ((Curves.Qrpm.budget p q).fresh + (2^33)⁻¹) ^ 2 + (2^61)⁻¹ +
      (12 * q / 2^80 + (2^42)⁻¹ +
        ((p.limit : ℝ≥0∞) * Stopped.Grades.priorRate (108 * q + 2^53) (Stopped.limit p)) ^
          (2⁻¹ : ℝ)) ^ 2) :
    W ^ (2⁻¹ : ℝ) ≤ (Curves.Qrpm.budget p q).event ^ (2⁻¹ : ℝ) + 24 * q / 2^80 := by
  set F := (Curves.Qrpm.budget p q).fresh
  have hc : ((2 : ℝ≥0∞)^61)⁻¹ ^ (2⁻¹ : ℝ) ≤ (2^30)⁻¹ := Curves.root_le_of_le_sq (by ennreal_num)
  have hk : (2^33 : ℝ≥0∞)⁻¹ + (2^30)⁻¹ + (2^42)⁻¹ + (2^35)⁻¹ + (2^35)⁻¹ ≤ (2^28)⁻¹ := by
    ennreal_num
  have hq : 12 * (q : ℝ≥0∞) / 2^80 + 12 * q / 2^80 = 24 * q / 2^80 := by
    rw [ENNReal.div_add_div_same, ← add_mul]; norm_num
  calc W ^ (2⁻¹ : ℝ) ≤ (F + (2^33)⁻¹) + (2^30)⁻¹ +
        (12 * q / 2^80 + (2^42)⁻¹ + ((12 * q / 2^80 + (2^35)⁻¹) + (2^35)⁻¹)) := by
        refine (Compare.root_mono hW).trans ((Curves.root_add_le _ _).trans ?_)
        rw [Stopped.Grades.rpow_inv_two_sq]
        exact add_le_add ((Curves.root_sq_add_le _ _).trans (add_le_add le_rfl hc))
          (add_le_add le_rfl (shadow_prior_root_le p q))
    _ = (F + ((2^33)⁻¹ + (2^30)⁻¹ + (2^42)⁻¹ + (2^35)⁻¹ + (2^35)⁻¹)) +
        (12 * q / 2^80 + 12 * q / 2^80) := by ring
    _ ≤ (F + (2^28)⁻¹) + 24 * q / 2^80 := by rw [hq]; gcongr
    _ ≤ _ := add_le_add (fresh_add_le_event_root p q) le_rfl

end leanSphincs.QuantumGame.Qrpm.Room
