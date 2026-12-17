module

public import Proof.Qrpm.Assembly.MassLoad

@[expose] public section

/-!
# The QRPM masked hybrid with the joint mass under one square root

The masked graded hybrid (GradedMasked's `uavg_win_runtime1R_le_graded_total_masked_pad`) for a
family of games against runtime 2 with records (`runtimeR`), at most `6q` sponge calls (the six-call
simulation of `q` permutation calls), the sponge mass averaged over a good set at most `6q κ` and
the read mass at most `ν`:

  `E P₁ ≤ (√(E P₂) + hybTermS q κ ν)² + bad`, `hybTermS q κ ν = √(4 · 6q · 6q κ) + √ν`.

The per-call weight `κ` is the **joint** weight of all hidden cells: structural (`u`), the
`H_msg` cells of capacity load `m` (`m β`), and further terms (mismatch, other cells), added as
masses (`uavg_mask_spongeMass_union_le`) before the one square root is taken.

* `hybTermS_eq`: `hybTermS q κ ν = 12 q √κ + √ν`.
* `hybTermS_add_le`: one square root of a sum is at most the sum of the square roots (the joint
  mass never loses against splitting); `split_load_eq`: the split alternative for `m` occupants
  of weight `u` costs `12 q m √u`, against `12 q √(m u)` jointly.
* `hybTermS_load`, `hybTermS_load18`: at structural weight `u` and digest weight `m u`, the hidden
  term is `12 q √((1 + m) u)`, i.e. at most `53 q √u` at `m = 18` (`12² · 19 ≤ 53²`), and at most
  `53 q / 2^80` at `u = 2^-160` (`sqrt_inv_two_pow_160`); coherent choice evaluates the whole term
  at `2q` (`hybTermS_two_mul`).
* `uavg_win_le_hybTermS`: the masked hybrid in this form.
* `uavg_mask_le_mass`: the masked average of a per-datum joint mass bound (masked comparison
  through an injection on the good set, no bad fraction inside the mass).
-/

open IPFunctor Matrix MeasureTheory
open scoped ENNReal ComplexOrder Kronecker

universe u v w

namespace leanSphincs.QuantumGame.Qrpm.Mass

open Quantum QuantumRuntime Quantum.Sponge Quantum.Xmss.Hybrid Quantum.Xmss.Assembly

/-! ## The hybrid term -/

section term

/-- **The target of the masked graded hybrid**: `√(4 · 6q · μ) + √ν` with the sponge-port mass
`μ = 6q κ` over at most `6q` sponge calls and the read-port mass `ν`. -/
noncomputable def hybTermS (q : ℕ) (κ ν : ℝ≥0∞) : ℝ≥0∞ :=
  (4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * q : ℕ) : ℝ≥0∞) * κ))) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)

theorem sqrt_sq (a : ℝ≥0∞) : (a ^ 2) ^ (2⁻¹ : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- **The hidden term is `12 q √κ`**. -/
theorem hybTermS_eq (q : ℕ) (κ ν : ℝ≥0∞) :
    hybTermS q κ ν = 12 * q * κ ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) := by
  have h : 4 * (((6 * q : ℕ) : ℝ≥0∞) * (((6 * q : ℕ) : ℝ≥0∞) * κ)) = (12 * q) ^ 2 * κ := by
    push_cast
    ring
  rw [hybTermS, h, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sqrt_sq]

theorem hybTermS_mono {q : ℕ} {κ κ' ν ν' : ℝ≥0∞} (hκ : κ ≤ κ') (hν : ν ≤ ν') :
    hybTermS q κ ν ≤ hybTermS q κ' ν' := by
  unfold hybTermS
  gcongr

/-- **One square root of the joint mass is at most the split square roots**. -/
theorem hybTermS_add_le (q : ℕ) (κ₁ κ₂ ν : ℝ≥0∞) :
    hybTermS q (κ₁ + κ₂) ν ≤ hybTermS q κ₁ ν + 12 * q * κ₂ ^ (2⁻¹ : ℝ) := by
  rw [hybTermS_eq, hybTermS_eq]
  calc 12 * q * (κ₁ + κ₂) ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ)
      ≤ 12 * q * (κ₁ ^ (2⁻¹ : ℝ) + κ₂ ^ (2⁻¹ : ℝ)) + ν ^ (2⁻¹ : ℝ) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ = _ := by ring

/-- `√(m u) = √m √u`. -/
theorem sqrt_mul (a b : ℝ≥0∞) : (a * b) ^ (2⁻¹ : ℝ) = a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) :=
  ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-- **The split control**: summing `m` separate hidden terms of weight `u` costs `12 q m √u`;
the joint mass costs `12 q √m √u`. -/
theorem split_load_eq (q m : ℕ) (u : ℝ≥0∞) :
    12 * q * ((m : ℝ≥0∞) * u) ^ (2⁻¹ : ℝ) = 12 * q * (m : ℝ≥0∞) ^ (2⁻¹ : ℝ) * u ^ (2⁻¹ : ℝ) ∧
      ∑ _i ∈ Finset.range m, 12 * q * u ^ (2⁻¹ : ℝ) = 12 * q * m * u ^ (2⁻¹ : ℝ) := by
  refine ⟨by rw [sqrt_mul]; ring, ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- **Structural weight `u` and digest weight `m u` jointly**: `12 q √((1 + m) u)`. -/
theorem hybTermS_load (q m : ℕ) (u ν : ℝ≥0∞) :
    hybTermS q (u + m * u) ν = 12 * q * ((1 + m : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * u ^ (2⁻¹ : ℝ) +
      ν ^ (2⁻¹ : ℝ) := by
  have h : u + m * u = ((1 + m : ℕ) : ℝ≥0∞) * u := by push_cast; ring
  rw [hybTermS_eq, h, sqrt_mul, mul_assoc (12 * (q : ℝ≥0∞))]

/-- **At load eighteen**: at most `53 q √u`, since `12 √19 ≤ 53`. -/
theorem hybTermS_load18 (q : ℕ) (u ν : ℝ≥0∞) :
    hybTermS q (u + 18 * u) ν ≤ 53 * q * u ^ (2⁻¹ : ℝ) + ν ^ (2⁻¹ : ℝ) := by
  have h := hybTermS_load q 18 u ν
  have h19 : 12 * ((1 + 18 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) ≤ 53 := by
    have hs : (12 : ℝ≥0∞) ^ 2 * ((1 + 18 : ℕ) : ℝ≥0∞) ≤ 53 ^ 2 := by
      exact_mod_cast (by norm_num : 12 ^ 2 * (1 + 18) ≤ 53 ^ 2)
    calc 12 * ((1 + 18 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)
        = ((12 : ℝ≥0∞) ^ 2 * ((1 + 18 : ℕ) : ℝ≥0∞)) ^ (2⁻¹ : ℝ) := by rw [sqrt_mul, sqrt_sq]
      _ ≤ ((53 : ℝ≥0∞) ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hs (by norm_num)
      _ = 53 := sqrt_sq _
  rw [Nat.cast_ofNat] at h
  rw [h]
  refine add_le_add ?_ le_rfl
  calc 12 * (q : ℝ≥0∞) * ((1 + 18 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ) * u ^ (2⁻¹ : ℝ)
      = q * (12 * ((1 + 18 : ℕ) : ℝ≥0∞) ^ (2⁻¹ : ℝ)) * u ^ (2⁻¹ : ℝ) := by ring
    _ ≤ q * 53 * u ^ (2⁻¹ : ℝ) := by gcongr
    _ = 53 * q * u ^ (2⁻¹ : ℝ) := by ring

/-- `√(2^-160) = 2^-80`. -/
theorem sqrt_inv_two_pow_160 : (((2 : ℝ≥0∞) ^ 160)⁻¹) ^ (2⁻¹ : ℝ) = ((2 : ℝ≥0∞) ^ 80)⁻¹ := by
  rw [ENNReal.inv_rpow, show (2 : ℝ≥0∞) ^ 160 = (2 ^ 80) ^ 2 by ring, sqrt_sq]

/-- **The hidden term at load eighteen and `u = 2^-160`**: at most `53 q / 2^80`. -/
theorem hybTermS_load18_keccak (q : ℕ) (ν : ℝ≥0∞) :
    hybTermS q (((2 : ℝ≥0∞) ^ 160)⁻¹ + 18 * ((2 : ℝ≥0∞) ^ 160)⁻¹) ν ≤
      53 * q * ((2 : ℝ≥0∞) ^ 80)⁻¹ + ν ^ (2⁻¹ : ℝ) :=
  (hybTermS_load18 q _ ν).trans_eq (by rw [sqrt_inv_two_pow_160])

/-- **Coherent choice**: the whole term at `2q` doubles the hidden part. -/
theorem hybTermS_two_mul (q : ℕ) (κ ν : ℝ≥0∞) :
    hybTermS (2 * q) κ ν = 2 * (12 * q * κ ^ (2⁻¹ : ℝ)) + ν ^ (2⁻¹ : ℝ) := by
  rw [hybTermS_eq]
  push_cast
  ring

end term

/-! ## The masked hybrid -/

section hybrid

variable {Θ : Type*} [Fintype Θ]
  {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  [AddCommGroup X] [AddCommGroup Z] [Nonempty X] [Nonempty Z]
  {S : Type} [Fintype S] [DecidableEq S] {M' : Type} [Fintype M'] [DecidableEq M']
  {Λ : LocalSig.{u, v}} (I : Λ.Interp) {Xf : QReg → Type w} {A : QReg} {γ : Type*}
  [MeasurableSpace γ]

/-- **The QRPM masked hybrid**: at most `6q` sponge calls, the sponge mass on the padded good set
`G` at most `6q κ` (one joint weight `κ`), the read mass at most `ν`, the bad fraction of `G`
paid once: `E P₁ ≤ (√(E P₂) + hybTermS q κ ν)² + bad`. -/
theorem uavg_win_le_hybTermS {E' : Type*} [Fintype E'] [Nonempty E']
    (L : Θ → Hw X Z) (Hhθ : Θ → Set Z) (Hkθ Hk'θ : Θ → Set X)
    (hL : ∀ θ, Covers (L θ) (Hhθ θ) (Hkθ θ) (Hk'θ θ))
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : Θ → SubState A) (f : Θ → (Σ u, Xf u) → γ) {E : Set γ} (hE : MeasurableSet E) (q : ℕ)
    (hq : ∀ θ, IFreeM.IsChargeBound (x θ) (portCharge fun i ↦
      if extCls X Z (Finset S × M') (recSpec S M') i then 0 else 1) (6 * q))
    (G : Θ × E' → Prop) [DecidablePred G] (κ ν : ℝ≥0∞)
    (hμ : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤
      ((6 * q : ℕ) : ℝ≥0∞) * κ)
    (hν : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (readMass (Hhθ t.1) (Hkθ t.1) (Hk'θ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤ ν) :
    uavg (fun θ ↦ (runtime1R X Z (L θ) m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ≤
      (uavg (fun θ ↦ (runtimeR m₀).evalDistMap I (x θ) (ρ θ) (f θ) E) ^ (2⁻¹ : ℝ) +
        hybTermS q κ ν) ^ 2 +
        (Fintype.card (Θ × E') : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun t ↦ ¬G t).card := by
  have h := uavg_win_runtime1R_le_graded_total_masked_pad I L Hhθ Hkθ Hk'θ hL m₀ x ρ f hE (6 * q)
    hq G _ ν hμ hν
  refine h.trans_eq ?_
  rw [hybTermS, add_assoc]

/-- **Masked average of a per-datum joint mass bound**: if the table `Θ` padded by `E` maps into
public data `P` and hidden values `V` injectively on the good set `G`, the masked quantity is
dominated on `G` by `g` at the image, and for every datum `g` sums over the hidden values to at
most `κ (N ∑ᵥ tr)` with traces at most `1` (the form of `sum_totalWeight_joint_le`), then the
masked average is at most `N κ`. -/
theorem uavg_mask_le_mass {E' P V : Type*} [Fintype E'] [Fintype P] [Fintype V]
    (e : Θ × E' → P × V) (G : Θ × E' → Prop) [DecidablePred G] (hinj : Set.InjOn e {t | G t})
    (hcard : Fintype.card P * Fintype.card V ≤ Fintype.card (Θ × E'))
    (f : Θ × E' → ℝ≥0∞) (g : P → V → ℝ≥0∞) (hfg : ∀ t, G t → f t ≤ g (e t).1 (e t).2)
    (N : ℕ) (κ : ℝ≥0∞) (tr : P → V → ℝ≥0∞) (htr : ∀ p v, tr p v ≤ 1)
    (hg : ∀ p, ∑ v, g p v ≤ κ * (N * ∑ v, tr p v)) :
    uavg (fun t ↦ if G t then f t else 0) ≤ N * κ := by
  refine uavg_mask_le_of_injOn e G hinj hcard f g hfg (N * κ) fun p ↦ (hg p).trans ?_
  calc κ * (N * ∑ v, tr p v) ≤ κ * (N * ∑ _v : V, (1 : ℝ≥0∞)) := by
        gcongr with v
        exact htr p v
    _ = N * κ * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- **The masked sponge mass of a union**: hidden families added by union cost the sum of their
masked masses; with each at most `6q κᵢ`, the union is at most `6q (κ₁ + κ₂)`. -/
theorem uavg_mask_spongeMass_union_le {E' : Type*} [Fintype E']
    (m₀ : Finset S × M') (x : Θ → QuantumComp Λ (recHwSpec X Z S M') Xf A)
    (ρ : Θ → SubState A) (G : Θ × E' → Prop) [DecidablePred G]
    (H₁ H₂ : Θ → Set Z) (K₁ K₂ K'₁ K'₂ : Θ → Set X) (q : ℕ) (κ₁ κ₂ : ℝ≥0∞)
    (h₁ : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (H₁ t.1) (K₁ t.1) (K'₁ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤
      ((6 * q : ℕ) : ℝ≥0∞) * κ₁)
    (h₂ : uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (H₂ t.1) (K₂ t.1) (K'₂ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤
      ((6 * q : ℕ) : ℝ≥0∞) * κ₂) :
    uavg (fun t : Θ × E' ↦ if G t then (runtimeR m₀).totalWeight I
      (spongeMass (H₁ t.1 ∪ H₂ t.1) (K₁ t.1 ∪ K₂ t.1) (K'₁ t.1 ∪ K'₂ t.1)) (x t.1)
        ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) ≤
      ((6 * q : ℕ) : ℝ≥0∞) * (κ₁ + κ₂) := by
  have hρ : ∀ θ, ((ρ θ).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) (S := S) m₀).init.matrix).PosSemidef :=
    fun θ ↦ (ρ θ).posSemidef.kronecker (runtimeR (X := X) (Z := Z) (S := S) m₀).init.posSemidef
  calc _ ≤ uavg (fun t : Θ × E' ↦ (if G t then (runtimeR m₀).totalWeight I
          (spongeMass (H₁ t.1) (K₁ t.1) (K'₁ t.1)) (x t.1)
            ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0) +
        (if G t then (runtimeR m₀).totalWeight I
          (spongeMass (H₂ t.1) (K₂ t.1) (K'₂ t.1)) (x t.1)
            ((ρ t.1).matrix ⊗ₖ (runtimeR (X := X) (Z := Z) m₀).init.matrix) else 0)) := by
        refine uavg_mono fun t ↦ ?_
        by_cases hG : G t
        · simp only [hG, ↓reduceIte]
          exact totalWeight_portMass_union_le I _ m₀ _ _ _ _ _ _ (x t.1) (hρ t.1)
        · simp [hG]
    _ = _ + _ := uavg_add _ _
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (mul_add _ _ _).symm

end hybrid

end leanSphincs.QuantumGame.Qrpm.Mass

end
