module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# Uniform averages of square-root hybrids

* **Averaging over a finite parameter** (`uavg`, the uniform average over a finite type). If
  `√P₁ θ ≤ √P₂ θ + ∑ⱼ √(4 μⱼ θ)` for every `θ`, then `E √P₁ ≤ E √P₂ + ∑ⱼ √(4 E μⱼ)`
  (`uavg_sqrt_le_of_hybrid`, Jensen for the square root, `uavg_sqrt_le`) and
  `E P₁ ≤ (√(E P₂) + ∑ⱼ √(4 E μⱼ))²` (`uavg_le_of_hybrid`, Minkowski in `L²`, `l2_tsum_le`).
-/

open scoped ENNReal

namespace Quantum.Xmss.Hybrid

section average

variable {Θ : Type*} [Fintype Θ]

/-- The uniform average over a finite type. -/
noncomputable def uavg (f : Θ → ℝ≥0∞) : ℝ≥0∞ :=
  (Fintype.card Θ : ℝ≥0∞)⁻¹ * ∑ θ, f θ

theorem uavg_mono {f g : Θ → ℝ≥0∞} (h : ∀ θ, f θ ≤ g θ) : uavg f ≤ uavg g := by
  unfold uavg
  gcongr with θ
  exact h θ

theorem uavg_add (f g : Θ → ℝ≥0∞) : uavg (fun θ ↦ f θ + g θ) = uavg f + uavg g := by
  simp only [uavg, Finset.sum_add_distrib, mul_add]

theorem uavg_const_mul (c : ℝ≥0∞) (f : Θ → ℝ≥0∞) : uavg (fun θ ↦ c * f θ) = c * uavg f := by
  simp only [uavg, ← Finset.mul_sum]
  ring

/-- Adding a uniform pad leaves the average of a function that ignores it unchanged. -/
theorem uavg_pad {A P : Type*} [Fintype A] [Fintype P] [Nonempty P] (f : A → ℝ≥0∞) :
    uavg (fun t : A × P ↦ f t.1) = uavg f := by
  have hP : (Fintype.card P : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_assoc ((Fintype.card A : ℝ≥0∞)⁻¹),
    ← mul_assoc ((Fintype.card P : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hP (ENNReal.natCast_ne_top _),
    one_mul]

theorem uavg_tsum (f : ℕ → Θ → ℝ≥0∞) : uavg (fun θ ↦ ∑' j, f j θ) = ∑' j, uavg (f j) := by
  simp only [uavg]
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]

/-- **Jensen for the square root**: the average of square roots is at most the square root of the
average. -/
theorem uavg_sqrt_le (f : Θ → ℝ≥0∞) :
    uavg (fun θ ↦ f θ ^ (2⁻¹ : ℝ)) ≤ uavg f ^ (2⁻¹ : ℝ) := by
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp [uavg]
  set c : ℝ≥0∞ := (Fintype.card Θ : ℝ≥0∞)⁻¹
  have hw : ∑ _θ : Θ, c = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ ↦ c)
    (fun θ ↦ f θ ^ (2⁻¹ : ℝ)) hw (p := 2) (by norm_num)
  simp only [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ← Finset.mul_sum] at h
  calc uavg (fun θ ↦ f θ ^ (2⁻¹ : ℝ))
      = ((c * ∑ θ, f θ ^ (2⁻¹ : ℝ)) ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.rpow_rpow_inv (by norm_num)]
        rfl
    _ ≤ (c * ∑ θ, f θ) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)

/-- The unweighted `L²` norm of a function on a finite type. -/
noncomputable def l2 (f : Θ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ θ, f θ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ)

theorem le_l2 (f : Θ → ℝ≥0∞) (θ : Θ) : f θ ≤ l2 f := by
  calc f θ = (f θ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) := (ENNReal.rpow_rpow_inv (by norm_num) _).symm
    _ ≤ l2 f := ENNReal.rpow_le_rpow
        (Finset.single_le_sum (f := fun θ ↦ f θ ^ (2 : ℝ)) (fun _ _ ↦ zero_le) (Finset.mem_univ θ))
        (by norm_num)

theorem l2_mul_self (f : Θ → ℝ≥0∞) : l2 f * l2 f = ∑ θ, f θ * f θ := by
  rw [l2, ← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [Nat.cast_ofNat, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, pow_two]

/-- **Cauchy-Schwarz.** -/
theorem sum_mul_le_l2_mul_l2 (f g : Θ → ℝ≥0∞) : ∑ θ, f θ * g θ ≤ l2 f * l2 g := by
  have h := ENNReal.inner_le_Lp_mul_Lq Finset.univ f g Real.HolderConjugate.two_two
  simpa only [l2, one_div] using h

/-- **Minkowski for two functions.** -/
theorem l2_add_le (f g : Θ → ℝ≥0∞) : l2 (fun θ ↦ f θ + g θ) ≤ l2 f + l2 g := by
  have h := ENNReal.Lp_add_le Finset.univ f g (p := 2) (by norm_num)
  simpa only [l2, one_div] using h

/-- **Minkowski for a countable family**: the `L²` norm of a sum is at most the sum of the norms. -/
theorem l2_tsum_le (f : ℕ → Θ → ℝ≥0∞) : l2 (fun θ ↦ ∑' j, f j θ) ≤ ∑' j, l2 (f j) := by
  set F : Θ → ℝ≥0∞ := fun θ ↦ ∑' j, f j θ
  set S := ∑' j, l2 (f j)
  have hsq : l2 F * l2 F ≤ l2 F * S := by
    calc l2 F * l2 F = ∑ θ, F θ * F θ := l2_mul_self F
      _ = ∑' j, ∑ θ, F θ * f j θ := by
        rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
        simp only [F, ENNReal.tsum_mul_left]
      _ ≤ ∑' j, l2 F * l2 (f j) := tsum_le_tsum fun j ↦ sum_mul_le_l2_mul_l2 F (f j)
      _ = l2 F * S := ENNReal.tsum_mul_left
  by_cases h0 : l2 F = 0
  · rw [h0]
    exact zero_le
  by_cases ht : l2 F = ⊤
  · suffices hS : S = ⊤ by rw [hS]; exact le_top
    have hsum : ∑ θ, F θ ^ (2 : ℝ) = ⊤ := by
      by_contra hne
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hne ht
    obtain ⟨θ, -, hθ⟩ := ENNReal.sum_eq_top.mp hsum
    have hFθ : F θ = ⊤ := by
      by_contra hne
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hne hθ
    refine top_le_iff.mp ?_
    calc ⊤ = F θ := hFθ.symm
      _ ≤ S := tsum_le_tsum fun j ↦ le_l2 (f j) θ
  exact (ENNReal.mul_le_mul_iff_right h0 ht).mp hsq

/-- The average is the scaled square of the `L²` norm of the square root. -/
theorem uavg_eq_l2_sqrt (f : Θ → ℝ≥0∞) :
    uavg f = (Fintype.card Θ : ℝ≥0∞)⁻¹ * (l2 fun θ ↦ f θ ^ (2⁻¹ : ℝ)) ^ 2 := by
  rw [uavg, l2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [← ENNReal.rpow_mul, Nat.cast_ofNat, show (2⁻¹ : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one]

/-- The square root of the average is the scaled `L²` norm of the square root. -/
theorem uavg_sqrt_eq (f : Θ → ℝ≥0∞) :
    uavg f ^ (2⁻¹ : ℝ) =
      (Fintype.card Θ : ℝ≥0∞)⁻¹ ^ (2⁻¹ : ℝ) * l2 (fun θ ↦ f θ ^ (2⁻¹ : ℝ)) := by
  rw [uavg, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), l2]
  simp only [← ENNReal.rpow_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

/-- **The hybrid averaged over the table, square-root form.** If, for every table `θ`,
`√P₁ θ ≤ √P₂ θ + ∑ⱼ √(4 μⱼ θ)`, then the same holds for the averages of the square roots, with the
averaged masses: `E √P₁ ≤ E √P₂ + ∑ⱼ √(4 E μⱼ)` (Jensen for the concave square root). -/
theorem uavg_sqrt_le_of_hybrid (P₁ P₂ : Θ → ℝ≥0∞) (μ : Θ → ℕ → ℝ≥0∞)
    (h : ∀ θ, P₁ θ ^ (2⁻¹ : ℝ) ≤ P₂ θ ^ (2⁻¹ : ℝ) + ∑' j, (4 * μ θ j) ^ (2⁻¹ : ℝ)) :
    uavg (fun θ ↦ P₁ θ ^ (2⁻¹ : ℝ)) ≤
      uavg (fun θ ↦ P₂ θ ^ (2⁻¹ : ℝ)) + ∑' j, (4 * uavg (fun θ ↦ μ θ j)) ^ (2⁻¹ : ℝ) := by
  refine (uavg_mono h).trans ?_
  rw [uavg_add, uavg_tsum]
  gcongr with j
  rw [← uavg_const_mul]
  exact uavg_sqrt_le _

/-- **The hybrid averaged over the table, probability form.** If, for every table `θ`,
`√P₁ θ ≤ √P₂ θ + ∑ⱼ √(4 μⱼ θ)`, then `E P₁ ≤ (√(E P₂) + ∑ⱼ √(4 E μⱼ))²` (Minkowski in `L²` of the
uniform table). -/
theorem uavg_le_of_hybrid (P₁ P₂ : Θ → ℝ≥0∞) (μ : Θ → ℕ → ℝ≥0∞)
    (h : ∀ θ, P₁ θ ^ (2⁻¹ : ℝ) ≤ P₂ θ ^ (2⁻¹ : ℝ) + ∑' j, (4 * μ θ j) ^ (2⁻¹ : ℝ)) :
    uavg P₁ ≤
      (uavg P₂ ^ (2⁻¹ : ℝ) + ∑' j, (4 * uavg (fun θ ↦ μ θ j)) ^ (2⁻¹ : ℝ)) ^ 2 := by
  set c : ℝ≥0∞ := (Fintype.card Θ : ℝ≥0∞)⁻¹
  have hl2 : l2 (fun θ ↦ P₁ θ ^ (2⁻¹ : ℝ)) ≤
      l2 (fun θ ↦ P₂ θ ^ (2⁻¹ : ℝ)) + ∑' j, l2 (fun θ ↦ (4 * μ θ j) ^ (2⁻¹ : ℝ)) := by
    calc l2 (fun θ ↦ P₁ θ ^ (2⁻¹ : ℝ))
        ≤ l2 (fun θ ↦ P₂ θ ^ (2⁻¹ : ℝ) + ∑' j, (4 * μ θ j) ^ (2⁻¹ : ℝ)) := by
          unfold l2
          gcongr with θ
          exact h θ
      _ ≤ l2 (fun θ ↦ P₂ θ ^ (2⁻¹ : ℝ)) + l2 (fun θ ↦ ∑' j, (4 * μ θ j) ^ (2⁻¹ : ℝ)) :=
          l2_add_le _ _
      _ ≤ _ := by
          gcongr
          exact l2_tsum_le fun j θ ↦ (4 * μ θ j) ^ (2⁻¹ : ℝ)
  have hsq : (c ^ (2⁻¹ : ℝ)) ^ 2 = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [uavg_eq_l2_sqrt, uavg_sqrt_eq]
  simp only [← uavg_const_mul, uavg_sqrt_eq]
  rw [ENNReal.tsum_mul_left, ← mul_add, mul_pow, hsq]
  gcongr

end average

end Quantum.Xmss.Hybrid

end
