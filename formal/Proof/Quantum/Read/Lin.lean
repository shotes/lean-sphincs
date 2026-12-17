module

public import VCVio.Quantum.Comp.Potential
public import VCVio.Quantum.Oracle.Emulated

@[expose] public section

/-!
# Linearized costs and their sums along a run

* **The cross term, linearized** (`cost_le_lin`, `cost_le_lin'`): for every `s > 0`,
  `ε + p + 2 √(ε' p) ≤ (1 + s) (ε + ε') + (1 + 1/s) p`.
* **Along a run** (`totalWeight_le_lin`, `totalWeight_le_add`): a weight below a linear
  combination of weights on the positive semidefinite inputs sums along any run to at most the
  same combination of the summed weights.
* **Optimizing the split** (`le_sq_add_of_forall_lin`): if `T ≤ (1 + s) a + (1 + 1/s) b + c` for
  every `s > 0`, then `T ≤ (√a + √b)² + c`. Hence a run's total read cost is at most
  `(√ΣE + √Σp)² + Σc` with sums along the run (`totalWeight_le_sq_add`).
-/

universe u v w u₁ v₁

open Matrix
open scoped ENNReal Kronecker ComplexOrder

namespace Quantum.Sponge

open Quantum

/-! ## The cross term, linearized -/

/-- `E + p + 2 √(E p)` as one `ofReal`. -/
theorem ofReal_cost_eq {E p : ℝ} (hE : 0 ≤ E) (hp : 0 ≤ p) :
    ENNReal.ofReal E + ENNReal.ofReal p + 2 * (ENNReal.ofReal E * ENNReal.ofReal p) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (E + p + 2 * (√E * √p)) := by
  rw [← ENNReal.ofReal_mul hE, ENNReal.ofReal_rpow_inv_two, Real.sqrt_mul hE,
    ENNReal.ofReal_add (add_nonneg hE hp) (by positivity), ENNReal.ofReal_add hE hp,
    ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- **The cross term, linearized**: `E + p + 2 √(E p) ≤ (1 + s) E + (1 + 1/s) p`. -/
theorem cost_le_lin {E p s : ℝ} (hs : 0 < s) (hE : 0 ≤ E) (hp : 0 ≤ p) :
    ENNReal.ofReal E + ENNReal.ofReal p + 2 * (ENNReal.ofReal E * ENNReal.ofReal p) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (1 + s) * ENNReal.ofReal E + ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal p := by
  rw [ofReal_cost_eq hE hp, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu := Real.sq_sqrt hE
  have hv := Real.sq_sqrt hp
  have hexp : s⁻¹ * (s * √E - √p) ^ 2 = s * E + s⁻¹ * p - 2 * (√E * √p) := by
    have h1 : s⁻¹ * (s * √E - √p) ^ 2 =
        (s⁻¹ * s) * s * √E ^ 2 - 2 * (s⁻¹ * s) * (√E * √p) + s⁻¹ * √p ^ 2 := by ring
    rw [h1, inv_mul_cancel₀ hs.ne', hu, hv]
    ring
  have h0 : 0 ≤ s⁻¹ * (s * √E - √p) ^ 2 := mul_nonneg (inv_nonneg.2 hs.le) (sq_nonneg _)
  nlinarith

theorem exists_ofReal_eq_nonneg (a : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ENNReal.ofReal a = ENNReal.ofReal A := by
  rcases le_total a 0 with h | h
  · exact ⟨0, le_rfl, by rw [ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]⟩
  · exact ⟨a, h, rfl⟩

/-- **A flip cost with separate cross term, linearized**:
`ε + p + 2 √(ε' p) ≤ (1 + s) (ε + ε') + (1 + 1/s) p`. -/
theorem cost_le_lin' {a a' p s : ℝ} (hs : 0 < s) (hp : 0 ≤ p) :
    ENNReal.ofReal a + ENNReal.ofReal p + 2 * (ENNReal.ofReal a' * ENNReal.ofReal p) ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (1 + s) * (ENNReal.ofReal a + ENNReal.ofReal a') +
        ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal p := by
  obtain ⟨A, hA, ha⟩ := exists_ofReal_eq_nonneg a
  obtain ⟨A', hA', ha'⟩ := exists_ofReal_eq_nonneg a'
  rw [ha, ha']
  have hL : ENNReal.ofReal A + ENNReal.ofReal p +
      2 * (ENNReal.ofReal A' * ENNReal.ofReal p) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (A + p + 2 * (√A' * √p)) := by
    rw [← ENNReal.ofReal_mul hA', ENNReal.ofReal_rpow_inv_two, Real.sqrt_mul hA',
      ENNReal.ofReal_add (add_nonneg hA hp) (by positivity), ENNReal.ofReal_add hA hp,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hR : ENNReal.ofReal (1 + s) * (ENNReal.ofReal A + ENNReal.ofReal A') +
      ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal p =
      ENNReal.ofReal ((1 + s) * (A + A') + (1 + s⁻¹) * p) := by
    rw [← ENNReal.ofReal_add hA hA', ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hL, hR]
  refine ENNReal.ofReal_le_ofReal ?_
  have hu := Real.sq_sqrt hA'
  have hv := Real.sq_sqrt hp
  have hexp : s⁻¹ * (s * √A' - √p) ^ 2 = s * A' + s⁻¹ * p - 2 * (√A' * √p) := by
    have h1 : s⁻¹ * (s * √A' - √p) ^ 2 =
        (s⁻¹ * s) * s * √A' ^ 2 - 2 * (s⁻¹ * s) * (√A' * √p) + s⁻¹ * √p ^ 2 := by ring
    rw [h1, inv_mul_cancel₀ hs.ne', hu, hv]
    ring
  have h0 : 0 ≤ s⁻¹ * (s * √A' - √p) ^ 2 := mul_nonneg (inv_nonneg.2 hs.le) (sq_nonneg _)
  nlinarith

/-! ## Weights along a run -/

section run

variable {spec : QuantumOracleSpec.{u₁, v₁}} (R : QuantumRuntime spec) {Λ : LocalSig.{u, v}}
  (I : Λ.Interp) {Ω : QReg → Type w} {A : QReg}

/-- **Summed weights, linearly**: a weight below `c₁ w₁ + c₂ w₂ + w₃` on the positive semidefinite
inputs sums along a run to at most `c₁ W₁ + c₂ W₂ + W₃`. -/
theorem totalWeight_le_lin (w w₁ w₂ w₃ : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (c₁ c₂ : ℝ≥0∞) (h : ∀ i σ, σ.PosSemidef → w i σ ≤ c₁ * w₁ i σ + c₂ * w₂ i σ + w₃ i σ)
    (x : QuantumComp Λ spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤
      c₁ * R.totalWeight I w₁ x ρ + c₂ * R.totalWeight I w₂ x ρ + R.totalWeight I w₃ x ρ := by
  unfold QuantumRuntime.totalWeight
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun j ↦ (R.queryWeight_mono I h x hρ j).trans_eq ?_
  rw [R.queryWeight_add I, R.queryWeight_add I, R.queryWeight_const_mul I,
    R.queryWeight_const_mul I]

/-- Summed weights are monotone and linear: `w ≤ c₁ w₁ + c₂ w₂` gives `W ≤ c₁ W₁ + c₂ W₂`. -/
theorem totalWeight_le_add (w w₁ w₂ : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (c₁ c₂ : ℝ≥0∞) (h : ∀ i σ, σ.PosSemidef → w i σ ≤ c₁ * w₁ i σ + c₂ * w₂ i σ)
    (x : QuantumComp Λ spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤ c₁ * R.totalWeight I w₁ x ρ + c₂ * R.totalWeight I w₂ x ρ := by
  unfold QuantumRuntime.totalWeight
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun j ↦ (R.queryWeight_mono I h x hρ j).trans_eq ?_
  rw [R.queryWeight_add I, R.queryWeight_const_mul I, R.queryWeight_const_mul I]

/-- `(√a + √b)²` in `ℝ≥0∞`. -/
theorem ofReal_sq_sqrt_add (a b : ℝ) :
    ENNReal.ofReal ((√a + √b) ^ 2) = (ENNReal.ofReal √a + ENNReal.ofReal b ^ (2⁻¹ : ℝ)) ^ 2 := by
  rw [ENNReal.ofReal_pow (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ENNReal.ofReal_rpow_inv_two]

/-- **Optimizing the split**: if `T ≤ (1 + s) a + (1 + 1/s) b + c` for every `s > 0`, then
`T ≤ (√a + √b)² + c`. -/
theorem le_sq_add_of_forall_lin {T a b c : ℝ≥0∞}
    (h : ∀ s : ℝ, 0 < s → T ≤ ENNReal.ofReal (1 + s) * a + ENNReal.ofReal (1 + s⁻¹) * b + c) :
    T ≤ (a ^ (2⁻¹ : ℝ) + b ^ (2⁻¹ : ℝ)) ^ 2 + c := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  by_cases hc : c = ⊤
  · simp [hc]
  obtain ⟨α, hα, rfl⟩ : ∃ α : ℝ, 0 ≤ α ∧ a = ENNReal.ofReal α :=
    ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ha).symm⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ, 0 ≤ β ∧ b = ENNReal.ofReal β :=
    ⟨b.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hb).symm⟩
  rw [ENNReal.ofReal_rpow_inv_two α, ← ofReal_sq_sqrt_add]
  have hs : ∀ s : ℝ, 0 < s →
      T ≤ ENNReal.ofReal ((1 + s) * α + (1 + s⁻¹) * β) + c := fun s hs ↦ by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact h s hs
  have hu := Real.sq_sqrt hα
  have hv := Real.sq_sqrt hβ
  rcases hα.eq_or_lt with hα0 | hαp
  · -- `a = 0`: `s` large.
    subst hα0
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεr : (0 : ℝ) < ε := hε
    refine (hs ((β + 1) / ε) (by positivity)).trans ?_
    rw [add_right_comm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hεr.le]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Real.sqrt_zero, zero_add, Real.sq_sqrt hβ, inv_div]
    have h1 : ε / (β + 1) * β ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  rcases hβ.eq_or_lt with hβ0 | hβp
  · -- `b = 0`: `s` small.
    subst hβ0
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεr : (0 : ℝ) < ε := hε
    refine (hs (ε / (α + 1)) (by positivity)).trans ?_
    rw [add_right_comm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hεr.le]
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [Real.sqrt_zero, add_zero, Real.sq_sqrt hα]
    have h1 : ε / (α + 1) * α ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · -- both positive: `s = √b / √a`.
    have hu0 : 0 < √α := Real.sqrt_pos.2 hαp
    have hv0 : 0 < √β := Real.sqrt_pos.2 hβp
    have key : (1 + √β / √α) * α + (1 + (√β / √α)⁻¹) * β = (√α + √β) ^ 2 := by
      calc (1 + √β / √α) * α + (1 + (√β / √α)⁻¹) * β
          = (1 + √β / √α) * √α ^ 2 + (1 + √α / √β) * √β ^ 2 := by rw [inv_div, hu, hv]
        _ = (√α + √β) ^ 2 := by
          have := hu0.ne'
          have := hv0.ne'
          field_simp
          ring
    rw [← key]
    exact hs (√β / √α) (by positivity)

/-- **The square-root form of a run's total cost**: a weight below
`(1 + s) a + (1 + 1/s) b + c` for every `s > 0` on the positive semidefinite inputs sums along a run
to at most `(√A + √B)² + C`, with `A`, `B`, `C` the summed weights of `a`, `b`, `c`. -/
theorem totalWeight_le_sq_add (w a b c : ∀ i, Matrix (spec.In i × R.D) (spec.In i × R.D) ℂ → ℝ≥0∞)
    (h : ∀ i σ, σ.PosSemidef → ∀ s : ℝ, 0 < s →
      w i σ ≤ ENNReal.ofReal (1 + s) * a i σ + ENNReal.ofReal (1 + s⁻¹) * b i σ + c i σ)
    (x : QuantumComp Λ spec Ω A) {ρ : Matrix (A × R.D) (A × R.D) ℂ} (hρ : ρ.PosSemidef) :
    R.totalWeight I w x ρ ≤
      (R.totalWeight I a x ρ ^ (2⁻¹ : ℝ) + R.totalWeight I b x ρ ^ (2⁻¹ : ℝ)) ^ 2 +
        R.totalWeight I c x ρ :=
  le_sq_add_of_forall_lin fun s hs ↦
    totalWeight_le_lin R I w a b c _ _ (fun i σ hσ ↦ h i σ hσ s hs) x hρ

end run

end Quantum.Sponge

end
