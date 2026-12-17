module

public import Proof.Quantum.StaticWave.Forecast
public import Proof.Quantum.StaticWave.Diagonal

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Stopped Security Base.Domination _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid
open scoped ENNReal Classical

/-- Drop the part of the input that cannot contribute to this branch. The
branch weight, not the probability of reaching the whole instrument, pays
for the complementary part. This avoids summing a unit loss per transcript. -/
theorem Weight.from_bad {A : Type} [Fintype A] [DecidableEq A] {f : SubState A → ℝ≥0∞}
    (h : Weight A f) (B : Set A) (ρ : SubState A) {c : ℝ≥0∞}
    (hz : f (retain Bᶜ ρ) = 0) (hb : f (retain B ρ) ≤ c * wt (retain B ρ)) :
    f ρ ≤ c * diagMass B ρ.matrix := by
  have h' := h.project B ρ
  rw [hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), add_zero] at h'
  rw [wt_retain] at hb
  exact ((Grades.sq_rpow_inv_two _).symm.le.trans
    ((pow_le_pow_left' h' 2).trans_eq (Grades.sq_rpow_inv_two _))).trans hb

variable {D Y V : Type} [Fintype D] [DecidableEq D] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  [Fintype V] [Nonempty V] {hit : Y → Bool} {view : Y → V} {c : ℕ} {ds : List D}
  {d : Multiset V} {n : ℕ}

noncomputable def trajectory (hit : Y → Bool) (ds : List D) (tr : List (D × Y)) : ℝ≥0∞ :=
  avg fun f : D → Y ↦ if grindR hit f ds = tr then 1 else 0

theorem trajectory_sum (hit : Y → Bool) (ds : List D) (g : List (D × Y) → ℝ≥0∞) :
    (∑' tr, trajectory hit ds tr * g tr) = avg fun f : D → Y ↦ g (grindR hit f ds) := by
  unfold trajectory avg
  simp only [mul_assoc, ENNReal.tsum_mul_left, Finset.sum_mul]
  congr 1
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [tsum_eq_single (grindR hit f ds) (fun tr ht ↦ by simp [Ne.symm ht])]
  simp

theorem sum_trajectory (hit : Y → Bool) (ds : List D) (w : ℝ≥0∞) :
    (∑' tr, trajectory hit ds tr * w) = w :=
  (trajectory_sum hit ds (fun _ ↦ w)).trans (avg_const _)

theorem forecast_trajectory (hc : Fibers hit view c) (hs : ds.Nodup)
    {φ : Multiset V → ℝ≥0∞} (hφ : Monotone' φ) :
    (∑' tr, trajectory hit ds tr * forecast φ (d + disclose (kept hit view tr)) n) ≤
      forecast φ d (n+1) := by
  rw [trajectory_sum hit ds (fun tr ↦ forecast φ (d + disclose (kept hit view tr)) n)]
  exact forecast_stopped hc hs hφ

/-- Disclosures and failures are part of the stopped experiment. The same
law weights the projected event, residual rate and total state. -/
theorem reserve_trajectory (hc : Fibers hit view c) (hs : ds.Nodup)
    {φ ε : Multiset V → ℝ≥0∞} (hφ : Monotone' φ) (hε : Monotone' ε)
    {f : List (D × Y) → ℝ≥0∞} {k e w : ℝ≥0∞}
    (h : ∀ tr, let d' := d + disclose (kept hit view tr)
               let a := trajectory hit ds tr
               f tr ^ (2⁻¹ : ℝ) ≤ reserve (a * forecast φ d' n)
                 (a * (forecast ε d' n * w)) (a * w) k e) :
    (∑' tr, f tr) ^ (2⁻¹ : ℝ) ≤ reserve (forecast φ d (n+1)) (forecast ε d (n+1) * w) w k e := by
  refine (reserve_tsum (p := fun tr ↦ trajectory hit ds tr * forecast φ (d + disclose (kept hit view tr)) n)
    (r := fun tr ↦ trajectory hit ds tr * (forecast ε (d + disclose (kept hit view tr)) n * w))
    (w := fun tr ↦ trajectory hit ds tr * w) h).trans ?_
  refine reserve_mono (forecast_trajectory hc hs hφ) ?_ (sum_trajectory _ _ _).le le_rfl le_rfl
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  exact mul_le_mul_left (forecast_trajectory hc hs hε) _

end leanSphincs.QuantumGame.StaticWave.Cut
