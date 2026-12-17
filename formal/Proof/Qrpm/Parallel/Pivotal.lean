module

public import Proof.Qrpm.Parallel.Rotation
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# The pivotal bound for a nonlocal group of commuting reads

Let `W_0, …, W_{n-1}` be pairwise commuting Hermitian involutions on an arbitrary finite register
`Ω` (in the application: compressed reads of a capacity table, one per representative address,
with all other registers in the frame), `B` the diagonal projector on an event `bad` and
`G = 1 - B`.

* **Pivotal witness** (`vsq_gen_le`). If at most `m` of the `W_i` can move a good basis state to a
  fixed bad basis state `ω'`, then `‖B (Σ_i W_i) G v‖² ≤ m Σ_i ‖B W_i G v‖²` (coordinatewise
  Cauchy–Schwarz). The usual source of the count is a fixed short witness of every bad state
  (`pivotCount_le_of_witness`).
* **Scalar good-to-bad estimate** (`vsq_port_le`). The positive-semidefinite form
  `tr (B W_i σ W_i) ≤ ε tr σ` on good low-grade `σ`, applied to rank-one `σ`.
* **Rotation** (`Rotation.lean`). The generator bound along `∏ (cos t + i sin t W_i)` gives
  `‖B ∏ W_i ψ‖ ≤ ‖B ψ‖ + (π/2) √(m |s| ε) ‖ψ‖` on a block where only the factors in `s` act
  (`sqrt_vsq_proj_prod_le_block`).
* **Mixed states** (`sqrt_trace_bad_conj_prod_le_count`). Columns of a square root of `ρ`, split
  by the activity pattern, and Minkowski over the columns give, for every positive semidefinite `ρ`,

  `√tr (B U ρ U†) ≤ √tr (B ρ) + (π/2) √(m ε Σ_i tr (A_i ρ))`,

  with `U = ∏_i W_i` and `A_i` the projector on the states where `W_i` acts. With every factor
  active this is `√tr (B U ρ U†) ≤ √tr (B ρ) + (π/2) √(m n ε) √tr ρ`
  (`sqrt_trace_bad_conj_prod_le`), and for a good input
  `tr (B U τ U†) ≤ (π/2)² m n ε tr τ` (`trace_bad_conj_prod_le`).

Grades: every `W_i` raises a grade `g` by at most one, so `U` raises it by at most the number of
active factors (`prod_support`). The scalar estimate is only required on grades at most `N`, and
the input must leave room for the active factors below `N`.
-/

open Matrix
open scoped ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open Quantum
open Quantum.Parallel (ind ind_mul_ind conjTranspose_ind re_trace_ind_mul ind_true re_diag_nonneg
  Keeps keeps_mul keeps_one)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {n : ℕ}

/-! ## Rank-one traces -/

theorem re_dot_proj (p : Ω → Prop) (a : Ω → ℂ) : (star a ⬝ᵥ proj p a).re = vsq (proj p a) := by
  classical
  simp only [dotProduct, Complex.re_sum, vsq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : p x
  · simp only [proj, h, ↓reduceIte, Pi.star_apply]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · simp [proj, h]

theorem re_trace_ind_conj_vecMulVec (p : Ω → Prop) (M : Matrix Ω Ω ℂ) (u : Ω → ℂ) :
    (ind p * MatrixMap.conj M (vecMulVec u (star u))).trace.re = vsq (proj p (M *ᵥ u)) := by
  rw [MatrixMap.conj_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, mul_vecMulVec,
    ind_mulVec, trace_vecMulVec, dotProduct_comm, re_dot_proj]

theorem re_trace_vecMulVec (u : Ω → ℂ) : (vecMulVec u (star u)).trace.re = vsq u := by
  have h := re_trace_ind_conj_vecMulVec (fun _ ↦ True) 1 u
  rw [ind_true, Matrix.one_mul, MatrixMap.conj_apply, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one, one_mulVec] at h
  rw [h]
  congr 1
  funext x
  exact proj_apply_of _ _ trivial

/-! ## The generator bound -/

/-- A fixed witness of at most `m` factors for every bad state bounds the pivotal count. -/
theorem pivotCount_le_of_witness (W : Fin n → Matrix Ω Ω ℂ) (bad : Ω → Prop) [DecidablePred bad]
    {m : ℕ} (h : ∀ ω', bad ω' → ∃ wit : Finset (Fin n), wit.card ≤ m ∧
      ∀ i ∉ wit, ∀ ω, ¬ bad ω → W i ω' ω = 0) :
    ∀ ω', bad ω' → (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m := by
  intro ω' hω'
  obtain ⟨wit, hcard, hwit⟩ := h ω' hω'
  refine le_trans (Finset.card_le_card fun i hi ↦ ?_) hcard
  obtain ⟨ω, hω, hne⟩ := (Finset.mem_filter.mp hi).2
  by_contra hi'
  exact hne (hwit i hi' ω hω)

/-- **Pivotal generator bound.** If at most `m` factors can move a good basis state to each bad
basis state, `‖B (Σ_i W_i) G v‖² ≤ m Σ_i ‖B W_i G v‖²`. -/
theorem vsq_gen_le (W : Fin n → Matrix Ω Ω ℂ) (bad : Ω → Prop) [DecidablePred bad] {m : ℕ}
    (hpiv : ∀ ω', bad ω' → (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    (v : Ω → ℂ) :
    vsq (proj bad ((∑ i, W i) *ᵥ proj (fun x ↦ ¬ bad x) v)) ≤
      m * ∑ i, vsq (proj bad (W i *ᵥ proj (fun x ↦ ¬ bad x) v)) := by
  set u := proj (fun x ↦ ¬ bad x) v
  simp only [vsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : bad x
  · simp only [proj_apply_of bad _ hx]
    set F := Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i x ω ≠ 0
    have hzero : ∀ i ∉ F, (W i *ᵥ u) x = 0 := by
      intro i hi
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : bad y
      · simp [u, proj_apply_of_not (fun x ↦ ¬ bad x) v (not_not.mpr hy)]
      · have : W i x y = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hne⟩)
        simp [this]
    have hsum : ((∑ i, W i) *ᵥ u) x = ∑ i ∈ F, (W i *ᵥ u) x := by
      rw [sum_mulVec, Finset.sum_apply]
      exact (Finset.sum_subset (Finset.subset_univ F) fun i _ hi ↦ hzero i hi).symm
    rw [hsum]
    calc ‖∑ i ∈ F, (W i *ᵥ u) x‖ ^ 2 ≤ (∑ i ∈ F, ‖(W i *ᵥ u) x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ F.card * ∑ i ∈ F, ‖(W i *ᵥ u) x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ m * ∑ i, ‖(W i *ᵥ u) x‖ ^ 2 := by
          refine mul_le_mul (by exact_mod_cast hpiv x hx)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              fun _ _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Nat.cast_nonneg m)
      _ = ∑ i, m * ‖(W i *ᵥ u) x‖ ^ 2 := Finset.mul_sum _ _ _
  · simp only [proj_apply_of_not bad _ hx, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, le_refl]

/-- **Scalar estimate on vectors.** The positive-semidefinite good-to-bad estimate of one factor,
on rank-one inputs. -/
theorem vsq_port_le (M : Matrix Ω Ω ℂ) (bad : Ω → Prop) (g : Ω → ℕ) (N : ℕ) {ε : ℝ}
    (hs : ∀ σ : Matrix Ω Ω ℂ, σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N) →
      (ind bad * MatrixMap.conj M σ).trace.re ≤ ε * σ.trace.re)
    (u : Ω → ℂ) (hu : ∀ x, u x ≠ 0 → ¬ bad x ∧ g x ≤ N) :
    vsq (proj bad (M *ᵥ u)) ≤ ε * vsq u := by
  have hσ := posSemidef_vecMulVec_self_star u
  have hB : ind bad * vecMulVec u (star u) = 0 := by
    rw [mul_vecMulVec, ind_mulVec]
    have : proj bad u = 0 := by
      funext x
      by_cases hx : bad x
      · rw [proj_apply_of _ _ hx]
        by_contra h
        exact (hu x h).1 hx
      · exact proj_apply_of_not _ _ hx
    rw [this]
    ext x y
    simp [vecMulVec_apply]
  have hg : ∀ ω' ω, vecMulVec u (star u) ω' ω ≠ 0 → g ω ≤ N := by
    intro ω' ω h
    rw [vecMulVec_apply] at h
    refine (hu ω fun h0 ↦ h ?_).2
    simp [h0]
  have h := hs _ hσ hB hg
  rwa [re_trace_ind_conj_vecMulVec, re_trace_vecMulVec] at h

/-! ## Blocks of an activity label -/

section block

variable (W : Fin n → Matrix Ω Ω ℂ) (act : Fin n → Ω → Prop) [∀ i, DecidablePred (act i)]

/-- The factors active at a basis state. -/
def pattern (x : Ω) : Finset (Fin n) := Finset.univ.filter fun i ↦ act i x

theorem countP_finRange_mem (s : Finset (Fin n)) :
    (List.finRange n).countP (fun i ↦ decide (i ∈ s)) = s.card := by
  have h : (Finset.univ.filter (· ∈ s)).card = s.card := by
    simp
  rw [← h, Finset.card_def, Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe,
    Multiset.coe_card, List.countP_eq_length_filter]

variable {W act}

theorem keeps_pattern (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω)) (j : Fin n) :
    Keeps (W j) (pattern act) := by
  intro ω ω' h
  ext i
  simp only [pattern, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hkeep i j ω' ω h

theorem keeps_prod_pattern (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω)) :
    Keeps (List.ofFn W).prod (pattern act) := by
  rw [List.ofFn_eq_map]
  induction List.finRange n with
  | nil => exact keeps_one _
  | cons j l ih => exact keeps_mul (keeps_pattern hkeep j) ih

/-- An idle factor fixes a vector supported where it is idle. -/
theorem mulVec_of_idle (hidle : ∀ i ω' ω, ¬ act i ω → W i ω' ω = (1 : Matrix Ω Ω ℂ) ω' ω)
    {i : Fin n} {u : Ω → ℂ} (hu : ∀ x, u x ≠ 0 → ¬ act i x) : W i *ᵥ u = u := by
  funext x
  have h : ∀ y, W i x y * u y = (1 : Matrix Ω Ω ℂ) x y * u y := by
    intro y
    by_cases hy : u y = 0
    · simp [hy]
    · rw [hidle i x y (hu y hy)]
  calc (W i *ᵥ u) x = ∑ y, W i x y * u y := rfl
    _ = ∑ y, (1 : Matrix Ω Ω ℂ) x y * u y := Finset.sum_congr rfl fun y _ ↦ h y
    _ = ((1 : Matrix Ω Ω ℂ) *ᵥ u) x := rfl
    _ = u x := by rw [one_mulVec]

/-- **Grades of the product.** The product keeps the activity pattern and raises the grade by at
most the number of active factors. -/
theorem prod_support (g : Ω → ℕ) (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω))
    (hidle : ∀ i ω' ω, ¬ act i ω → W i ω' ω = (1 : Matrix Ω Ω ℂ) ω' ω) {ω' ω : Ω}
    (h : (List.ofFn W).prod ω' ω ≠ 0) :
    pattern act ω' = pattern act ω ∧ g ω' ≤ g ω + (pattern act ω).card := by
  refine ⟨keeps_prod_pattern hkeep ω ω' h, ?_⟩
  rw [← countP_finRange_mem (pattern act ω)]
  rw [List.ofFn_eq_map] at h
  generalize List.finRange n = l at h ⊢
  induction l generalizing ω' with
  | nil =>
      simp only [List.map_nil, List.prod_nil] at h
      by_cases he : ω' = ω
      · subst he; simp
      · exact absurd (Matrix.one_apply_ne he) h
  | cons j l ih =>
      rw [List.map_cons, List.prod_cons] at h
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hW := left_ne_zero_of_mul hz
      have hP := right_ne_zero_of_mul hz
      have hzω := ih hP
      have hpat : pattern act z = pattern act ω := by
        clear ih hz hW hzω h
        induction l generalizing z with
        | nil =>
            simp only [List.map_nil, List.prod_nil] at hP
            by_cases he : z = ω
            · rw [he]
            · exact absurd (Matrix.one_apply_ne he) hP
        | cons k l ihl =>
            rw [List.map_cons, List.prod_cons] at hP
            obtain ⟨z', -, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
            exact (keeps_pattern hkeep k z' z (left_ne_zero_of_mul hz')).trans
              (ihl z' (right_ne_zero_of_mul hz'))
      rw [List.countP_cons]
      by_cases hj : act j z
      · have hjω : j ∈ pattern act ω := by
          rw [← hpat]; simp [pattern, hj]
        have := hg j ω' z hW
        simp only [hjω, decide_true, ↓reduceIte]
        omega
      · have h1 := hidle j ω' z hj
        have hxz : ω' = z := by
          by_contra hne
          rw [Matrix.one_apply_ne hne] at h1
          exact hW h1
        subst hxz
        omega

/-- **Rotation bound on one block.** For a vector on which exactly the factors in `s` act, of grade
leaving room for them below `N`,
`‖B ∏_i W_i ψ‖ ≤ ‖B ψ‖ + (π/2) √(m |s| ε) ‖ψ‖`. -/
theorem sqrt_vsq_proj_prod_le_block (hH : ∀ i, (W i)ᴴ = W i) (hI : ∀ i, W i * W i = 1)
    (hC : ∀ i j, Commute (W i) (W j)) (bad : Ω → Prop) [DecidablePred bad] (g : Ω → ℕ) (N : ℕ)
    (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω))
    (hidle : ∀ i ω' ω, ¬ act i ω → W i ω' ω = (1 : Matrix Ω Ω ℂ) ω' ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i (σ : Matrix Ω Ω ℂ), σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N) →
      (ind bad * MatrixMap.conj (W i) σ).trace.re ≤ ε * σ.trace.re)
    {m : ℕ}
    (hpiv : ∀ ω', bad ω' → (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    (s : Finset (Fin n)) (ψ : Ω → ℂ) (hψ : ∀ x, ψ x ≠ 0 → pattern act x = s ∧ g x + s.card ≤ N) :
    √(vsq (proj bad ((List.ofFn W).prod *ᵥ ψ))) ≤
      √(vsq (proj bad ψ)) + Real.pi / 2 * √(m * (s.card * ε)) * √(vsq ψ) := by
  by_cases hψ0 : ∃ x, ψ x ≠ 0
  swap
  · have : ψ = 0 := funext fun x ↦ by
      by_contra h
      exact hψ0 ⟨x, h⟩
    subst this
    simp only [mulVec_zero]
    have h0 : proj bad (0 : Ω → ℂ) = 0 := by simpa using proj_smul bad 0 0
    rw [h0, vsq_zero, Real.sqrt_zero]
    positivity
  obtain ⟨x₀, hx₀⟩ := hψ0
  have hsN : s.card ≤ N := by have := (hψ x₀ hx₀).2; omega
  set l := List.finRange n
  have hl : List.ofFn W = l.map W := List.ofFn_eq_map
  have hsum : (l.map W).sum = ∑ i, W i := by rw [← hl, List.sum_ofFn]
  rw [hl]
  refine sqrt_vsq_proj_prod_le W ψ l (fun i _ ↦ hH i) (fun i _ ↦ hI i)
    (fun i _ j _ ↦ hC i j) bad (by positivity) fun t _ ↦ ?_
  set w := rot W ψ t l
  have hw : ∀ x, w x ≠ 0 → pattern act x = s ∧ g x ≤ N := by
    intro x hx
    have h := rot_support W ψ l g (fun x ↦ pattern act x = s) s
      (fun i _ _ x y h ↦ hg i x y h)
      (fun i _ x y h hy ↦ (keeps_pattern hkeep i y x h).trans hy)
      (fun i _ hi x y hy ↦ hidle i x y fun ha ↦ hi (by
        rw [← hy]; simp [pattern, ha]))
      (N := N - s.card) (fun x hx ↦ ⟨(hψ x hx).1, by have := (hψ x hx).2; omega⟩) t x hx
    rw [countP_finRange_mem] at h
    exact ⟨h.1, by omega⟩
  set u := proj (fun x ↦ ¬ bad x) w
  have hu : ∀ x, u x ≠ 0 → pattern act x = s ∧ ¬ bad x ∧ g x ≤ N := by
    intro x hx
    by_cases hb : bad x
    · exact absurd (proj_apply_of_not (fun x ↦ ¬ bad x) w (not_not.mpr hb)) hx
    · have hx' : w x ≠ 0 := by
        rwa [show u x = w x from proj_apply_of (fun x ↦ ¬ bad x) w hb] at hx
      exact ⟨(hw x hx').1, hb, (hw x hx').2⟩
  have hvw : vsq u ≤ vsq ψ :=
    (vsq_proj_le _ _).trans (vsq_rot W ψ l (fun i _ ↦ hH i) (fun i _ ↦ hI i)
      (fun i _ j _ ↦ hC i j) t).le
  have hterm : ∀ i, vsq (proj bad (W i *ᵥ u)) ≤ if i ∈ s then ε * vsq ψ else 0 := by
    intro i
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      exact (vsq_port_le (W i) bad g N (hs i) u fun x hx ↦ (hu x hx).2).trans
        (mul_le_mul_of_nonneg_left hvw hε)
    · simp only [hi, ↓reduceIte]
      have : W i *ᵥ u = u := mulVec_of_idle hidle fun x hx ha ↦ hi (by
        rw [← (hu x hx).1]; simp [pattern, ha])
      rw [this, proj_proj_not, vsq_zero]
  rw [hsum]
  calc vsq (proj bad ((∑ i, W i) *ᵥ u)) ≤ m * ∑ i, vsq (proj bad (W i *ᵥ u)) :=
        vsq_gen_le W bad hpiv w
    _ ≤ m * ∑ i, (if i ∈ s then ε * vsq ψ else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg m)
    _ = m * (s.card * ε) * vsq ψ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring

end block

/-! ## Mixed states -/

section mixed

/-- Squared norms add over vectors with disjoint labelled supports. -/
theorem vsq_sum_of_disjoint {β : Type} [Fintype β] (f : β → Ω → ℂ) (lab : Ω → β)
    (h : ∀ b x, f b x ≠ 0 → lab x = b) : vsq (∑ b, f b) = ∑ b, vsq (f b) := by
  have hz : ∀ x b, b ≠ lab x → f b x = 0 := fun x b hb ↦ by
    by_contra h'
    exact hb (h b x h').symm
  simp only [vsq, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (lab x) (fun b _ hb ↦ hz x b hb) (by simp),
    Finset.sum_eq_single (lab x) (fun b _ hb ↦ by rw [hz x b hb, norm_zero]; ring) (by simp)]

theorem sum_proj_eq {β : Type} [Fintype β] [DecidableEq β] (lab : Ω → β) (v : Ω → ℂ) :
    ∑ b, proj (fun x ↦ lab x = b) v = v := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (lab x)
    (fun b _ hb ↦ proj_apply_of_not _ _ fun h ↦ hb h.symm) (by simp),
    proj_apply_of (fun y ↦ lab y = lab x) v rfl]

open scoped MatrixOrder in
/-- A positive semidefinite matrix is a sum of rank-one terms `c_k c_k†`. -/
theorem exists_eq_sum_vecMulVec {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) :
    ∃ c : Ω → Ω → ℂ, ρ = ∑ k, vecMulVec (c k) (star (c k)) := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨fun k x ↦ star (B k x), ?_⟩
  rw [hB]
  ext x y
  simp [Matrix.mul_apply, vecMulVec_apply, star_eq_conjTranspose]

theorem re_trace_ind_conj_sum (p : Ω → Prop) (M : Matrix Ω Ω ℂ) (c : Ω → Ω → ℂ) :
    (ind p * MatrixMap.conj M (∑ k, vecMulVec (c k) (star (c k)))).trace.re =
      ∑ k, vsq (proj p (M *ᵥ c k)) := by
  rw [map_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ re_trace_ind_conj_vecMulVec p M (c k)

theorem re_trace_ind_sum (p : Ω → Prop) (c : Ω → Ω → ℂ) :
    (ind p * ∑ k, vecMulVec (c k) (star (c k))).trace.re = ∑ k, vsq (proj p (c k)) := by
  have h := re_trace_ind_conj_sum p 1 c
  rw [MatrixMap.conj_apply, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  simpa only [one_mulVec] using h

variable {W : Fin n → Matrix Ω Ω ℂ} {act : Fin n → Ω → Prop} [∀ i, DecidablePred (act i)]

/-- **The nonlocal transition on mixed states, with active counts.** For every positive
semidefinite `ρ` leaving room for the active factors below `N`,
`√tr (B U ρ U†) ≤ √tr (B ρ) + (π/2) √(m ε Σ_i tr (A_i ρ))`, `U = ∏_i W_i`. -/
theorem sqrt_trace_bad_conj_prod_le_count (hH : ∀ i, (W i)ᴴ = W i) (hI : ∀ i, W i * W i = 1)
    (hC : ∀ i j, Commute (W i) (W j)) (bad : Ω → Prop) [DecidablePred bad] (g : Ω → ℕ) (N : ℕ)
    (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω))
    (hidle : ∀ i ω' ω, ¬ act i ω → W i ω' ω = (1 : Matrix Ω Ω ℂ) ω' ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i (σ : Matrix Ω Ω ℂ), σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N) →
      (ind bad * MatrixMap.conj (W i) σ).trace.re ≤ ε * σ.trace.re)
    {m : ℕ}
    (hpiv : ∀ ω', bad ω' → (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef)
    (hρg : ∀ ω' ω, ρ ω' ω ≠ 0 → g ω + (Finset.univ.filter fun i ↦ act i ω).card ≤ N) :
    √((ind bad * MatrixMap.conj (List.ofFn W).prod ρ).trace.re) ≤
      √((ind bad * ρ).trace.re) +
        Real.pi / 2 * √(m * ε * ∑ i, (ind (act i) * ρ).trace.re) := by
  obtain ⟨c, hc⟩ := exists_eq_sum_vecMulVec hρ
  set U := (List.ofFn W).prod
  -- the columns, split by activity pattern
  set ψ : Ω × Finset (Fin n) → Ω → ℂ := fun j ↦ proj (fun x ↦ pattern act x = j.2) (c j.1)
  have hψc : ∀ k, ∑ s, ψ (k, s) = c k := fun k ↦ sum_proj_eq (pattern act) (c k)
  have hψsupp : ∀ j x, ψ j x ≠ 0 → pattern act x = j.2 ∧ c j.1 x ≠ 0 := by
    intro j x hx
    by_cases h : pattern act x = j.2
    · exact ⟨h, by
        rwa [show ψ j x = c j.1 x from proj_apply_of (fun y ↦ pattern act y = j.2) (c j.1) h] at hx⟩
    · exact absurd (proj_apply_of_not (fun y ↦ pattern act y = j.2) (c j.1) h) hx
  -- a nonzero column coordinate is a nonzero diagonal entry
  have hdiag : ∀ k x, c k x ≠ 0 → ρ x x ≠ 0 := by
    intro k x hk h0
    have hre : (ρ x x).re = ∑ k', ‖c k' x‖ ^ 2 := by
      rw [hc, Matrix.sum_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hpos : 0 < ∑ k', ‖c k' x‖ ^ 2 :=
      lt_of_lt_of_le (by positivity : 0 < ‖c k x‖ ^ 2)
        (Finset.single_le_sum (f := fun k' ↦ ‖c k' x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k))
    rw [h0, Complex.zero_re] at hre
    linarith
  have hblock : ∀ j x, ψ j x ≠ 0 → pattern act x = j.2 ∧ g x + j.2.card ≤ N := by
    intro j x hx
    obtain ⟨hp, hcx⟩ := hψsupp j x hx
    refine ⟨hp, ?_⟩
    have := hρg x x (hdiag j.1 x hcx)
    rwa [show (Finset.univ.filter fun i ↦ act i x) = j.2 from hp] at this
  -- the three traces as column sums
  have hUsplit : ∀ (M : Matrix Ω Ω ℂ), Keeps M (pattern act) → ∀ k,
      vsq (proj bad (M *ᵥ c k)) = ∑ s, vsq (proj bad (M *ᵥ ψ (k, s))) := by
    intro M hM k
    conv_lhs => rw [← hψc k, mulVec_sum, proj_sum]
    refine vsq_sum_of_disjoint _ (pattern act) fun s x hx ↦ ?_
    by_cases hb : bad x
    · rw [proj_apply_of bad _ hb] at hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact (hM y x (left_ne_zero_of_mul hy)).trans (hψsupp _ y (right_ne_zero_of_mul hy)).1
    · exact absurd (proj_apply_of_not bad _ hb) hx
  have hkeepU : Keeps U (pattern act) := keeps_prod_pattern hkeep
  have hT1 : (ind bad * MatrixMap.conj U ρ).trace.re =
      ∑ j, vsq (proj bad (U *ᵥ ψ j)) := by
    rw [hc, re_trace_ind_conj_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ hUsplit U hkeepU k
  have hT2 : (ind bad * ρ).trace.re = ∑ j, vsq (proj bad (ψ j)) := by
    rw [hc, re_trace_ind_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := hUsplit 1 (keeps_one _) k
    simpa only [one_mulVec] using this
  have hT3 : ∑ i, (ind (act i) * ρ).trace.re = ∑ j, (j.2.card : ℝ) * vsq (ψ j) := by
    have hcnt : ∀ k, ∑ i, vsq (proj (act i) (c k)) =
        ∑ s : Finset (Fin n), (s.card : ℝ) * vsq (ψ (k, s)) := by
      intro k
      have hl : ∀ x, ∑ i, ‖proj (act i) (c k) x‖ ^ 2 = (pattern act x).card * ‖c k x‖ ^ 2 := by
        intro x
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, pattern, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases ha : act i x
        · rw [proj_apply_of (act i) (c k) ha]; simp [ha]
        · rw [proj_apply_of_not (act i) (c k) ha]; simp [ha]
      have hr : ∀ x, ∑ s : Finset (Fin n), (s.card : ℝ) * ‖ψ (k, s) x‖ ^ 2 =
          (pattern act x).card * ‖c k x‖ ^ 2 := by
        intro x
        rw [Finset.sum_eq_single (pattern act x)
          (fun s _ hs ↦ by
            rw [show ψ (k, s) x = 0 from
              proj_apply_of_not (fun y ↦ pattern act y = s) (c k) fun h ↦ hs h.symm]; simp)
          (by simp)]
        rw [show ψ (k, pattern act x) x = c k x from
          proj_apply_of (fun y ↦ pattern act y = pattern act x) (c k) rfl]
      simp only [vsq, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))]
      exact Finset.sum_congr rfl fun x _ ↦ (hl x).trans (hr x).symm
    rw [Fintype.sum_prod_type, ← Finset.sum_congr rfl fun k _ ↦ hcnt k]
    simp only [hc, re_trace_ind_sum]
    exact Finset.sum_comm
  -- Minkowski over the split columns
  have hX : ∀ j, √(vsq (proj bad (U *ᵥ ψ j))) ≤ √(vsq (proj bad (ψ j))) +
      Real.pi / 2 * √(m * (j.2.card * ε)) * √(vsq (ψ j)) := fun j ↦
    sqrt_vsq_proj_prod_le_block hH hI hC bad g N hg hkeep hidle hε hs hpiv j.2 (ψ j) (hblock j)
  have hM := sqrt_sum_sq_le Finset.univ (fun j ↦ Real.sqrt_nonneg _) hX
  have hsq : ∀ a : ℝ, 0 ≤ a → √a ^ 2 = a := fun a ha ↦ Real.sq_sqrt ha
  simp only [hsq _ (vsq_nonneg _)] at hM
  rw [hT1, hT2, hT3]
  refine hM.trans (add_le_add le_rfl (le_of_eq ?_))
  have hG : ∀ j : Ω × Finset (Fin n), (Real.pi / 2 * √(m * (j.2.card * ε)) * √(vsq (ψ j))) ^ 2 =
      (Real.pi / 2) ^ 2 * (m * ε * ((j.2.card : ℝ) * vsq (ψ j))) := by
    intro j
    rw [mul_pow, mul_pow, hsq _ (by positivity), hsq _ (vsq_nonneg _)]
    ring
  simp only [hG]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

/-- **The nonlocal transition on mixed states.** For every positive semidefinite `ρ` of grade at
most `N`, with the scalar estimate on grades at most `N + n`,
`√tr (B U ρ U†) ≤ √tr (B ρ) + (π/2) √(m n ε) √tr ρ`, `U = ∏_i W_i`. -/
theorem sqrt_trace_bad_conj_prod_le {n : ℕ}
    (W : Fin n → Matrix Ω Ω ℂ) (hH : ∀ i, (W i)ᴴ = W i) (hI : ∀ i, W i * W i = 1)
    (hC : ∀ i j, Commute (W i) (W j)) (bad : Ω → Prop) [DecidablePred bad]
    (g : Ω → ℕ) (N : ℕ) (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i (σ : Matrix Ω Ω ℂ), σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N + n) →
      (ind bad * MatrixMap.conj (W i) σ).trace.re ≤ ε * σ.trace.re)
    (m : ℕ) (hpiv : ∀ ω', bad ω' →
      (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) (hρg : ∀ ω' ω, ρ ω' ω ≠ 0 → g ω ≤ N) :
    √((ind bad * MatrixMap.conj (List.ofFn W).prod ρ).trace.re) ≤
      √((ind bad * ρ).trace.re) + Real.pi / 2 * √(m * n * ε) * √(ρ.trace.re) := by
  have h := sqrt_trace_bad_conj_prod_le_count (act := fun _ _ ↦ True) hH hI hC bad g (N + n) hg
    (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ h ↦ absurd trivial h) hε hs hpiv hρ
    (fun ω' ω h ↦ by simpa using hρg ω' ω h)
  simp only [ind_true, Matrix.one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  refine h.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [mul_assoc (Real.pi / 2), ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ m * n * ε)]
  congr 2
  ring

/-- **The nonlocal transition from a good input.** For a positive semidefinite good input `τ`
(`B τ = 0`) of grade at most `N`, with the scalar estimate on grades at most `N + n`,
`tr (B U τ U†) ≤ (π/2)² m n ε tr τ`, `U = ∏_i W_i`. -/
theorem trace_bad_conj_prod_le {n : ℕ}
    (W : Fin n → Matrix Ω Ω ℂ) (hH : ∀ i, (W i)ᴴ = W i) (hI : ∀ i, W i * W i = 1)
    (hC : ∀ i j, Commute (W i) (W j)) (bad : Ω → Prop) [DecidablePred bad]
    (g : Ω → ℕ) (N : ℕ) (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i (σ : Matrix Ω Ω ℂ), σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N + n) →
      (ind bad * MatrixMap.conj (W i) σ).trace.re ≤ ε * σ.trace.re)
    (m : ℕ) (hpiv : ∀ ω', bad ω' →
      (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    {τ : Matrix Ω Ω ℂ} (hτ : τ.PosSemidef) (hB : ind bad * τ = 0)
    (hτg : ∀ ω' ω, τ ω' ω ≠ 0 → g ω ≤ N) :
    (ind bad * MatrixMap.conj (List.ofFn W).prod τ).trace.re ≤
      (Real.pi / 2) ^ 2 * (m * n * ε) * τ.trace.re := by
  have h := sqrt_trace_bad_conj_prod_le W hH hI hC bad g N hg hε hs m hpiv hτ hτg
  rw [hB, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero, zero_add,
    Real.sqrt_le_left (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Matrix.PosSemidef.trace_nonneg hτ |> fun h ↦ (Complex.nonneg_iff.mp h).1)]

/-- **The nonlocal transition from a good input, with active counts.** -/
theorem trace_bad_conj_prod_le_count (hH : ∀ i, (W i)ᴴ = W i) (hI : ∀ i, W i * W i = 1)
    (hC : ∀ i j, Commute (W i) (W j)) (bad : Ω → Prop) [DecidablePred bad] (g : Ω → ℕ) (N : ℕ)
    (hg : ∀ i ω' ω, W i ω' ω ≠ 0 → g ω' ≤ g ω + 1)
    (hkeep : ∀ i j ω' ω, W j ω' ω ≠ 0 → (act i ω' ↔ act i ω))
    (hidle : ∀ i ω' ω, ¬ act i ω → W i ω' ω = (1 : Matrix Ω Ω ℂ) ω' ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ i (σ : Matrix Ω Ω ℂ), σ.PosSemidef → ind bad * σ = 0 →
      (∀ ω' ω, σ ω' ω ≠ 0 → g ω ≤ N) →
      (ind bad * MatrixMap.conj (W i) σ).trace.re ≤ ε * σ.trace.re)
    {m : ℕ}
    (hpiv : ∀ ω', bad ω' → (Finset.univ.filter fun i ↦ ∃ ω, ¬ bad ω ∧ W i ω' ω ≠ 0).card ≤ m)
    {τ : Matrix Ω Ω ℂ} (hτ : τ.PosSemidef) (hB : ind bad * τ = 0)
    (hτg : ∀ ω' ω, τ ω' ω ≠ 0 → g ω + (Finset.univ.filter fun i ↦ act i ω).card ≤ N) :
    (ind bad * MatrixMap.conj (List.ofFn W).prod τ).trace.re ≤
      (Real.pi / 2) ^ 2 * (m * ε * ∑ i, (ind (act i) * τ).trace.re) := by
  have h := sqrt_trace_bad_conj_prod_le_count hH hI hC bad g N hg hkeep hidle hε hs hpiv hτ hτg
  have hnn : 0 ≤ ∑ i, (ind (act i) * τ).trace.re := Finset.sum_nonneg fun i _ ↦ by
    rw [re_trace_ind_mul]
    exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> simp [re_diag_nonneg hτ x]
  rw [hB, Matrix.trace_zero, Complex.zero_re, Real.sqrt_zero, zero_add,
    Real.sqrt_le_left (by positivity)] at h
  rwa [mul_pow, Real.sq_sqrt (by positivity)] at h

end mixed

end leanSphincs.QuantumGame.Parallel.Qrpm
