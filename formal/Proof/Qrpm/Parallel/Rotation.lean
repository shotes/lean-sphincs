module

public import Proof.Quantum.Parallel.AddressBlocks
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Interpolating a product of commuting Hermitian involutions

Let `W_i` (`i ∈ l`) be pairwise commuting Hermitian involutions of a finite coordinate space and
`B` the restriction to the coordinates satisfying `p` (`G` the restriction to the others). The
product `∏ W_i` is the endpoint `t = π/2` of the unitary curve

`V(t) = ∏_i (cos t + i sin t W_i)`,  `V' = i (Σ_i W_i) V`,  `V(π/2) = i^|l| ∏ W_i`.

**Theorem** (`sqrt_vsq_proj_prod_le`). If along the curve, for `v = V(t) ψ`, the off-diagonal
block of the generator satisfies `‖B (Σ_i W_i) G v‖² ≤ A ‖ψ‖²`, then

`‖B ∏_i W_i ψ‖ ≤ ‖B ψ‖ + (π/2) √A ‖ψ‖`.

Proof. `f(t) = ‖B V(t) ψ‖²` has `f' = 2 Re ⟨B v, i B S v⟩`. The diagonal block `⟨B v, i S B v⟩`
is `i` times a real number (`S` Hermitian), so only `B S G v` remains and `f' ≤ 2 √f √A ‖ψ‖`.
The mean-value theorem for `√(f + η)` and `η ↓ 0` give the bound.

The hypothesis is only needed on the curve. The support lemma `rot_support` proves that the curve
stays in a block of a kept activity label and grows a grade by at most the number of factors
active on the block, so a generator bound proved on low grades applies.

Vectors are coordinate functions `Ω → ℂ`, with squared norm `vsq v = Σ_x ‖v x‖²`.
-/

open Matrix
open scoped ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

section vec

variable {Ω : Type} [Fintype Ω]

/-- The squared Euclidean norm of a coordinate vector. -/
noncomputable def vsq (v : Ω → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

theorem vsq_nonneg (v : Ω → ℂ) : 0 ≤ vsq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vsq_zero : vsq (0 : Ω → ℂ) = 0 := by simp [vsq]

theorem vsq_smul (c : ℂ) (v : Ω → ℂ) : vsq (c • v) = ‖c‖ ^ 2 * vsq v := by
  simp only [vsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

open scoped Classical in
/-- The restriction of a vector to the coordinates satisfying `p`. -/
noncomputable def proj (p : Ω → Prop) (v : Ω → ℂ) : Ω → ℂ := fun x ↦ if p x then v x else 0

theorem proj_apply_of (p : Ω → Prop) (v : Ω → ℂ) {x : Ω} (h : p x) : proj p v x = v x := by
  classical
  simp [proj, h]

theorem proj_apply_of_not (p : Ω → Prop) (v : Ω → ℂ) {x : Ω} (h : ¬ p x) : proj p v x = 0 := by
  classical
  simp [proj, h]

theorem proj_add (p : Ω → Prop) (v w : Ω → ℂ) : proj p (v + w) = proj p v + proj p w := by
  classical
  funext x
  by_cases h : p x <;> simp [proj, h]

theorem proj_smul (p : Ω → Prop) (c : ℂ) (v : Ω → ℂ) : proj p (c • v) = c • proj p v := by
  classical
  funext x
  by_cases h : p x <;> simp [proj, h]

theorem proj_sum {β : Type} (s : Finset β) (p : Ω → Prop) (f : β → Ω → ℂ) :
    proj p (∑ b ∈ s, f b) = ∑ b ∈ s, proj p (f b) := by
  classical
  funext x
  by_cases h : p x <;> simp [proj, h, Finset.sum_apply]

theorem proj_add_proj_not (p : Ω → Prop) (v : Ω → ℂ) : proj p v + proj (fun x ↦ ¬ p x) v = v := by
  classical
  funext x
  by_cases h : p x <;> simp [proj, h]

theorem proj_proj_not (p : Ω → Prop) (v : Ω → ℂ) : proj p (proj (fun x ↦ ¬ p x) v) = 0 := by
  classical
  funext x
  by_cases h : p x <;> simp [proj, h]

theorem vsq_proj_le (p : Ω → Prop) (v : Ω → ℂ) : vsq (proj p v) ≤ vsq v := by
  classical
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases h : p x <;> simp [proj, h]

theorem ind_mulVec [DecidableEq Ω] (p : Ω → Prop) (v : Ω → ℂ) :
    Quantum.Parallel.ind p *ᵥ v = proj p v := by
  classical
  funext x
  by_cases h : p x <;> simp [Quantum.Parallel.ind, proj, h, mulVec_diagonal]

/-- Cauchy–Schwarz for the coordinate inner product. -/
theorem norm_dot_le (u v : Ω → ℂ) : ‖star u ⬝ᵥ v‖ ≤ √(vsq u) * √(vsq v) := by
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ x, ‖u x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
        simp
    _ ≤ √(vsq u) * √(vsq v) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem dot_proj_proj (p : Ω → Prop) (u v : Ω → ℂ) :
    star (proj p u) ⬝ᵥ proj p v = star (proj p u) ⬝ᵥ v := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : p x <;> simp [proj, h]

/-- The expectation of a Hermitian matrix is real. -/
theorem im_dot_mulVec_self {H : Matrix Ω Ω ℂ} (hH : Hᴴ = H) (u : Ω → ℂ) :
    (star u ⬝ᵥ (H *ᵥ u)).im = 0 := by
  have h : (starRingEnd ℂ) (star u ⬝ᵥ (H *ᵥ u)) = star u ⬝ᵥ (H *ᵥ u) := by
    simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hxy : star (H y x) = H x y := by
      have := congrFun (congrFun hH x) y
      rwa [conjTranspose_apply] at this
    simp only [RCLike.star_def, Complex.conj_conj] at hxy ⊢
    rw [hxy]
    ring
  exact Complex.conj_eq_iff_im.mp h

/-- The squared norm along a differentiable curve. -/
theorem hasDerivAt_vsq {u : ℝ → Ω → ℂ} {u' : Ω → ℂ} {t : ℝ} (h : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ vsq (u s)) (2 * (star (u t) ⬝ᵥ u').re) t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ (hasDerivAt_pi.1 h x).norm_sq
  refine hs.congr_deriv ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [dotProduct, Complex.re_sum, Complex.inner, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm, Complex.star_def]

theorem hasDerivAt_mulVec (M : Matrix Ω Ω ℂ) {w : ℝ → Ω → ℂ} {w' : Ω → ℂ} {t : ℝ}
    (h : HasDerivAt w w' t) : HasDerivAt (fun s ↦ M *ᵥ w s) (M *ᵥ w') t := by
  refine hasDerivAt_pi.2 fun x ↦ ?_
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun y _ ↦ (hasDerivAt_pi.1 h y).const_mul (M x y)

theorem hasDerivAt_proj (p : Ω → Prop) {w : ℝ → Ω → ℂ} {w' : Ω → ℂ} {t : ℝ}
    (h : HasDerivAt w w' t) : HasDerivAt (fun s ↦ proj p (w s)) (proj p w') t := by
  classical
  refine hasDerivAt_pi.2 fun x ↦ ?_
  by_cases hp : p x
  · simpa [proj, hp] using hasDerivAt_pi.1 h x
  · simpa [proj, hp] using hasDerivAt_const t (0 : ℂ)

/-- **Minkowski for families**: if `X_j ≤ F_j + G_j` with nonnegative terms, then
`√Σ X_j² ≤ √Σ F_j² + √Σ G_j²`. -/
theorem sqrt_sum_sq_le {J : Type} (s : Finset J) {X F G : J → ℝ} (hX : ∀ j, 0 ≤ X j)
    (h : ∀ j, X j ≤ F j + G j) :
    √(∑ j ∈ s, X j ^ 2) ≤ √(∑ j ∈ s, F j ^ 2) + √(∑ j ∈ s, G j ^ 2) := by
  have hsq : ∑ j ∈ s, X j ^ 2 ≤ (√(∑ j ∈ s, F j ^ 2) + √(∑ j ∈ s, G j ^ 2)) ^ 2 := by
    have hF0 : 0 ≤ ∑ j ∈ s, F j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hG0 : 0 ≤ ∑ j ∈ s, G j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt s F G
    calc ∑ j ∈ s, X j ^ 2 ≤ ∑ j ∈ s, (F j + G j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (hX j) (h j) 2
      _ = ∑ j ∈ s, F j ^ 2 + 2 * ∑ j ∈ s, F j * G j + ∑ j ∈ s, G j ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := by
          rw [add_sq, Real.sq_sqrt hF0, Real.sq_sqrt hG0]
          nlinarith
  calc √(∑ j ∈ s, X j ^ 2) ≤ √((√(∑ j ∈ s, F j ^ 2) + √(∑ j ∈ s, G j ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end vec

/-! ## The rotation curve -/

section curve

variable {Ω κ : Type} [Fintype Ω] [DecidableEq Ω] (W : κ → Matrix Ω Ω ℂ) (ψ : Ω → ℂ)

/-- The curve `∏_{i ∈ l} (cos t + i sin t W_i) ψ`, the head of the list applied last. -/
noncomputable def rot (t : ℝ) : List κ → Ω → ℂ
  | [] => ψ
  | i :: l => (Real.cos t : ℂ) • rot t l + (Complex.I * Real.sin t) • (W i *ᵥ rot t l)

@[simp] theorem rot_nil (t : ℝ) : rot W ψ t [] = ψ := rfl

theorem rot_cons (t : ℝ) (i : κ) (l : List κ) :
    rot W ψ t (i :: l) =
      (Real.cos t : ℂ) • rot W ψ t l + (Complex.I * Real.sin t) • (W i *ᵥ rot W ψ t l) := rfl

theorem rot_zero (l : List κ) : rot W ψ 0 l = ψ := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [rot_cons, ih]

theorem rot_zero_vec (t : ℝ) (l : List κ) : rot W 0 t l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [rot_cons, ih]

/-- The endpoint is the product up to the phase `i^|l|`. -/
theorem rot_pi_div_two (l : List κ) :
    rot W ψ (Real.pi / 2) l = Complex.I ^ l.length • ((l.map W).prod *ᵥ ψ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [rot_cons, ih, Real.cos_pi_div_two, Real.sin_pi_div_two, List.map_cons, List.prod_cons,
        List.length_cons, mulVec_smul, ← mulVec_mulVec]
      simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, mul_one, zero_add]
      rw [smul_smul, pow_succ, mul_comm]

/-- The generator of the curve. -/
theorem hasDerivAt_rot (l : List κ) (hsq : ∀ i ∈ l, W i * W i = 1)
    (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (W i) (W j)) (t : ℝ) :
    HasDerivAt (fun s ↦ rot W ψ s l) (Complex.I • ((l.map W).sum *ᵥ rot W ψ t l)) t := by
  induction l with
  | nil => simpa using hasDerivAt_const t ψ
  | cons i l ih =>
      have ih := ih (fun j hj ↦ hsq j (List.mem_cons_of_mem i hj))
        (fun j hj k hk ↦ hc j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk))
      have h1 := (Real.hasDerivAt_cos t).ofReal_comp
      have h2 := ((Real.hasDerivAt_sin t).ofReal_comp).const_mul Complex.I
      have hd := (h1.smul ih).add (h2.smul (hasDerivAt_mulVec (W i) ih))
      simp only [rot_cons]
      convert hd using 1
      set w := rot W ψ t l
      set S := (l.map W).sum
      have hcomm : W i * S = S * W i := by
        have : ∀ l' : List κ, (∀ j ∈ l', j ∈ i :: l) →
            W i * (l'.map W).sum = (l'.map W).sum * W i := by
          intro l' hl'
          induction l' with
          | nil => simp
          | cons j l' ihl =>
              rw [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul,
                (hc i (List.mem_cons_self) j (hl' j List.mem_cons_self)).eq,
                ihl fun k hk ↦ hl' k (List.mem_cons_of_mem j hk)]
        exact this l fun j hj ↦ List.mem_cons_of_mem i hj
      have hWS : W i *ᵥ (S *ᵥ w) = S *ᵥ (W i *ᵥ w) := by
        rw [mulVec_mulVec, mulVec_mulVec, hcomm]
      have hWW : W i *ᵥ (W i *ᵥ w) = w := by
        rw [mulVec_mulVec, hsq i List.mem_cons_self, one_mulVec]
      rw [List.map_cons, List.sum_cons, add_mulVec, mulVec_add, mulVec_add, mulVec_smul,
        mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, hWW, hWS]
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg]
      linear_combination (Real.sin t : ℂ) * w x * Complex.I_sq

theorem conjTranspose_sum_map (l : List κ) (hH : ∀ i ∈ l, (W i)ᴴ = W i) :
    ((l.map W).sum)ᴴ = (l.map W).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
      rw [List.map_cons, List.sum_cons, conjTranspose_add, hH i List.mem_cons_self,
        ih fun j hj ↦ hH j (List.mem_cons_of_mem i hj)]

theorem re_I_mul_dot_herm {H : Matrix Ω Ω ℂ} (hH : Hᴴ = H) (u : Ω → ℂ) :
    (Complex.I * (star u ⬝ᵥ (H *ᵥ u))).re = 0 := by
  simp [Complex.mul_re, im_dot_mulVec_self hH u]

/-- The curve is unitary. -/
theorem vsq_rot (l : List κ) (hH : ∀ i ∈ l, (W i)ᴴ = W i) (hsq : ∀ i ∈ l, W i * W i = 1)
    (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (W i) (W j)) (t : ℝ) : vsq (rot W ψ t l) = vsq ψ := by
  have hd : ∀ s, HasDerivAt (fun s ↦ vsq (rot W ψ s l)) 0 s := by
    intro s
    have h := hasDerivAt_vsq (hasDerivAt_rot W ψ l hsq hc s)
    rwa [dotProduct_smul, smul_eq_mul, re_I_mul_dot_herm (conjTranspose_sum_map W l hH),
      mul_zero] at h
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa [rot_zero] using hconst

/-- **Rotation bound on a curve.** If the off-diagonal block of the generator is bounded along the
curve, `‖B (Σ W_i) G V(t)ψ‖² ≤ A ‖ψ‖²` for `0 ≤ t ≤ π/2`, then
`‖B V(π/2) ψ‖ ≤ ‖B ψ‖ + (π/2) √A ‖ψ‖`. -/
theorem sqrt_vsq_proj_rot_le (l : List κ) (hH : ∀ i ∈ l, (W i)ᴴ = W i)
    (hsq : ∀ i ∈ l, W i * W i = 1) (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (W i) (W j))
    (p : Ω → Prop) {A : ℝ} (hA : 0 ≤ A)
    (hgen : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      vsq (proj p ((l.map W).sum *ᵥ proj (fun x ↦ ¬ p x) (rot W ψ t l))) ≤ A * vsq ψ) :
    √(vsq (proj p (rot W ψ (Real.pi / 2) l))) ≤
      √(vsq (proj p ψ)) + Real.pi / 2 * √A * √(vsq ψ) := by
  set S := (l.map W).sum
  have hS : Sᴴ = S := conjTranspose_sum_map W l hH
  set K := √A * √(vsq ψ)
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set f : ℝ → ℝ := fun s ↦ vsq (proj p (rot W ψ s l))
  set f' : ℝ → ℝ := fun s ↦ 2 * (star (proj p (rot W ψ s l)) ⬝ᵥ
    proj p (Complex.I • (S *ᵥ rot W ψ s l))).re
  have hf : ∀ s, HasDerivAt f (f' s) s := fun s ↦
    hasDerivAt_vsq (hasDerivAt_proj p (hasDerivAt_rot W ψ l hsq hc s))
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ vsq_nonneg _
  -- the derivative only sees the off-diagonal block
  have hf' : ∀ s ∈ Set.Icc 0 (Real.pi / 2), f' s ≤ 2 * √(f s) * K := by
    intro s hs
    set w := rot W ψ s l
    set u := proj p w
    set g := proj p (S *ᵥ proj (fun x ↦ ¬ p x) w)
    have hsplit : star u ⬝ᵥ proj p (Complex.I • (S *ᵥ w)) =
        Complex.I * (star u ⬝ᵥ (S *ᵥ u)) + Complex.I * (star u ⬝ᵥ g) := by
      conv_lhs => rw [← proj_add_proj_not p w]
      rw [mulVec_add, smul_add, proj_add, dotProduct_add, proj_smul, proj_smul, dotProduct_smul,
        dotProduct_smul, dot_proj_proj, smul_eq_mul, smul_eq_mul]
    have hre : f' s = 2 * (Complex.I * (star u ⬝ᵥ g)).re := by
      change 2 * (star u ⬝ᵥ proj p (Complex.I • (S *ᵥ w))).re = _
      rw [hsplit, Complex.add_re, re_I_mul_dot_herm hS u, zero_add]
    have hle : (Complex.I * (star u ⬝ᵥ g)).re ≤ √(vsq u) * √(vsq g) :=
      (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_I, one_mul]; exact norm_dot_le u g)
    have hg : √(vsq g) ≤ K := by
      rw [show K = √(A * vsq ψ) from (Real.sqrt_mul hA _).symm]
      exact Real.sqrt_le_sqrt (hgen s hs)
    rw [hre]
    have := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg (vsq u))
    nlinarith
  -- mean value theorem on `√(f + η)`
  have key : ∀ η > 0, √(f (Real.pi / 2) + η) ≤ √(f 0 + η) + Real.pi / 2 * K := by
    intro η hη
    have hpos : ∀ s, 0 < f s + η := fun s ↦ add_pos_of_nonneg_of_pos (hf0 s) hη
    have hg : ∀ s, HasDerivAt (fun s ↦ √(f s + η)) (f' s / (2 * √(f s + η))) s := fun s ↦
      ((hf s).add_const η).sqrt (hpos s).ne'
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ √(f s + η))
      (fun s ↦ f' s / (2 * √(f s + η))) Real.pi_div_two_pos
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt) (fun s _ ↦ hg s)
    have hsq : 0 < √(f c + η) := Real.sqrt_pos.mpr (hpos c)
    have hcK : f' c / (2 * √(f c + η)) ≤ K := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := hf' c (Set.Ioo_subset_Icc_self hc)
      have h2 : √(f c) ≤ √(f c + η) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    rw [hceq, sub_zero, div_le_iff₀ Real.pi_div_two_pos] at hcK
    linarith
  -- let `η ↓ 0`
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := key (ε ^ 2) (by positivity)
  have h1 : √(f (Real.pi / 2)) ≤ √(f (Real.pi / 2) + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √(f 0 + ε ^ 2) ≤ √(f 0) + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    · nlinarith [Real.sq_sqrt (hf0 0), Real.sqrt_nonneg (f 0)]
  have hf00 : f 0 = vsq (proj p ψ) := by simp only [f, rot_zero]
  rw [← hf00]
  simp only [K] at h
  linarith

/-- **Rotation bound for the product.** Under the hypotheses of `sqrt_vsq_proj_rot_le`,
`‖B ∏_i W_i ψ‖ ≤ ‖B ψ‖ + (π/2) √A ‖ψ‖`. -/
theorem sqrt_vsq_proj_prod_le (l : List κ) (hH : ∀ i ∈ l, (W i)ᴴ = W i)
    (hsq : ∀ i ∈ l, W i * W i = 1) (hc : ∀ i ∈ l, ∀ j ∈ l, Commute (W i) (W j))
    (p : Ω → Prop) {A : ℝ} (hA : 0 ≤ A)
    (hgen : ∀ t ∈ Set.Icc 0 (Real.pi / 2),
      vsq (proj p ((l.map W).sum *ᵥ proj (fun x ↦ ¬ p x) (rot W ψ t l))) ≤ A * vsq ψ) :
    √(vsq (proj p ((l.map W).prod *ᵥ ψ))) ≤
      √(vsq (proj p ψ)) + Real.pi / 2 * √A * √(vsq ψ) := by
  have h := sqrt_vsq_proj_rot_le W ψ l hH hsq hc p hA hgen
  rwa [rot_pi_div_two, proj_smul, vsq_smul, norm_pow, Complex.norm_I, one_pow, one_pow,
    one_mul] at h

/-- **Support of the curve.** Let every factor keep a block label `blk`, raise a grade `g` by at
most one, and act as the identity on the block for the factors outside `s`. Then the curve from a
vector in the block, of grade at most `N`, stays in the block with grade at most `N` plus the
number of factors in `s`. -/
theorem rot_support [DecidableEq κ] (l : List κ) (g : Ω → ℕ) (blk : Ω → Prop) (s : Finset κ)
    (hg : ∀ i ∈ l, i ∈ s → ∀ x y, W i x y ≠ 0 → g x ≤ g y + 1)
    (hkeep : ∀ i ∈ l, ∀ x y, W i x y ≠ 0 → blk y → blk x)
    (hidle : ∀ i ∈ l, i ∉ s → ∀ x y, blk y → W i x y = (1 : Matrix Ω Ω ℂ) x y)
    {N : ℕ} (hψ : ∀ x, ψ x ≠ 0 → blk x ∧ g x ≤ N) (t : ℝ) :
    ∀ x, rot W ψ t l x ≠ 0 → blk x ∧ g x ≤ N + l.countP (fun i ↦ decide (i ∈ s)) := by
  induction l with
  | nil => simpa using hψ
  | cons i l ih =>
      have ih := ih (fun j hj ↦ hg j (List.mem_cons_of_mem i hj))
        (fun j hj ↦ hkeep j (List.mem_cons_of_mem i hj))
        (fun j hj ↦ hidle j (List.mem_cons_of_mem i hj))
      set w := rot W ψ t l
      have hW : ∀ x, (W i *ᵥ w) x ≠ 0 →
          blk x ∧ g x ≤ N + l.countP (fun i ↦ decide (i ∈ s)) + if i ∈ s then 1 else 0 := by
        intro x hx
        obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have hWy := left_ne_zero_of_mul hy
        obtain ⟨hb, hgy⟩ := ih y (right_ne_zero_of_mul hy)
        refine ⟨hkeep i List.mem_cons_self x y hWy hb, ?_⟩
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte]
          have := hg i List.mem_cons_self hi x y hWy
          omega
        · have h1 := hidle i List.mem_cons_self hi x y hb
          have hxy : x = y := by
            by_contra hne
            rw [Matrix.one_apply_ne hne] at h1
            exact hWy h1
          subst hxy
          simp only [hi, ↓reduceIte]
          omega
      intro x hx
      change ((Real.cos t : ℂ) • w + (Complex.I * Real.sin t) • (W i *ᵥ w)) x ≠ 0 at hx
      rw [List.countP_cons]
      by_cases hw : w x = 0
      · have hx' : (W i *ᵥ w) x ≠ 0 := by
          intro h0
          apply hx
          simp [hw, h0]
        obtain ⟨hb, hgx⟩ := hW x hx'
        refine ⟨hb, ?_⟩
        simp only [decide_eq_true_eq] at hgx ⊢
        omega
      · obtain ⟨hb, hgx⟩ := ih x hw
        refine ⟨hb, ?_⟩
        simp only [decide_eq_true_eq]
        split_ifs <;> omega

end curve

end leanSphincs.QuantumGame.Parallel.Qrpm
