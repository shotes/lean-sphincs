module

public import Proof.Quantum.Parallel.Fresh

@[expose] public section

/-!
# One capacity group of a mixed layer: representatives, grades and witnesses

For a homogeneous group of `P` wires calling one scalar port `portOp C read` on a shared table
register `S`, the response subtraction (`Quantum.Parallel.subOp`) turns the group into one call
per distinct address. Here the representatives' layer is written as the product of the
operators

`W j = layerOp C (repSet read {j}) = Π_j V_j + (1 - Π_j)`,

`Π_j` the projector on "wire `j` represents its address", `V_j` the framed scalar call on wire `j`
(`repW_eq`). With responses of exponent two (`∀ y, y + y = 0`) every `W j` is a Hermitian
involution, and they commute (`conjTranspose_repW`, `repW_mul_self`, `commute_repW`);
`(List.ofFn W).prod` is the representatives' layer (`prod_repW`).

The event `B` of the table register is arbitrary, not a union of cells. Two scalar facts about
the port are imported as hypotheses:

* `ScalarFreshAt C read B g N r`: framed by nothing, a good input supported on grades `≤ N`
  goes to bad weight at most `r` times its trace;
* `PortWitness C read B wit`: a nonzero scalar entry into a bad output either changes a row of
  the output's chosen witness at the queried address, or the input is already bad.

From them: every `W j` takes good inputs supported on grades `≤ N` to bad weight at most `r`
(`trace_bad_conj_repW_le`), every `W j` raises the grade by at most one (`growsBy_repW`), and a
bad output row receives contributions from good inputs through at most `m` of the `W j`
(`card_repW_le`): distinct representatives have distinct addresses.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Parallel

/-! ## Grades -/

section grade

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- A nonzero entry raises the grade by at most `k`. -/
def GrowsBy (g : Ω → ℕ) (k : ℕ) (M : Matrix Ω Ω ℂ) : Prop :=
  ∀ ω' ω, M ω' ω ≠ 0 → g ω' ≤ g ω + k

variable {g : Ω → ℕ}

theorem GrowsBy.mono {k k' : ℕ} {M : Matrix Ω Ω ℂ} (h : GrowsBy g k M) (hk : k ≤ k') :
    GrowsBy g k' M :=
  fun ω' ω hω ↦ (h ω' ω hω).trans (Nat.add_le_add_left hk _)

theorem growsBy_mul {k l : ℕ} {M N : Matrix Ω Ω ℂ} (hM : GrowsBy g k M) (hN : GrowsBy g l N) :
    GrowsBy g (k + l) (M * N) := by
  intro ω' ω h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hM ω' x (left_ne_zero_of_mul hx)
  have h2 := hN x ω (right_ne_zero_of_mul hx)
  omega

theorem growsBy_add {k : ℕ} {M N : Matrix Ω Ω ℂ} (hM : GrowsBy g k M) (hN : GrowsBy g k N) :
    GrowsBy g k (M + N) := by
  intro ω' ω h
  rw [Matrix.add_apply] at h
  by_cases hm : M ω' ω = 0
  · rw [hm, zero_add] at h
    exact hN ω' ω h
  · exact hM ω' ω hm

theorem growsBy_ind (p : Ω → Prop) : GrowsBy g 0 (ind p) := by
  intro ω' ω h
  rw [ind_apply] at h
  split_ifs at h with hω
  · rw [hω.1, add_zero]
  · exact absurd rfl h

theorem growsBy_one : GrowsBy g 0 (1 : Matrix Ω Ω ℂ) := by
  rw [← ind_true]
  exact growsBy_ind _

/-- The conjugate of a supported operator by a grade-raising matrix is supported. -/
theorem querySupportedOn_conj {k N : ℕ} {M ρ : Matrix Ω Ω ℂ} (hM : GrowsBy g k M)
    (hρ : QuerySupportedOn g (Set.Iic N) ρ) :
    QuerySupportedOn g (Set.Iic (N + k)) (MatrixMap.conj M ρ) := by
  intro ω' ω h
  rw [MatrixMap.conj_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hy2 : (Mᴴ) y ω ≠ 0 := right_ne_zero_of_mul hy
  rw [conjTranspose_apply, star_ne_zero] at hy2
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy)
  obtain ⟨h1, h2⟩ := hρ x y (right_ne_zero_of_mul hx)
  have h3 := hM ω' x (left_ne_zero_of_mul hx)
  have h4 := hM ω y hy2
  rw [Set.mem_Iic] at h1 h2 ⊢
  rw [Set.mem_Iic]
  omega

theorem querySupportedOn_conj_ind {N : ℕ} (p : Ω → Prop) {ρ : Matrix Ω Ω ℂ}
    (hρ : QuerySupportedOn g (Set.Iic N) ρ) :
    QuerySupportedOn g (Set.Iic N) (MatrixMap.conj (ind p) ρ) :=
  querySupportedOn_conj (growsBy_ind p) hρ

/-- If two matrices agree after multiplying a Hermitian `σ`, their conjugations of `σ` agree. -/
theorem conj_eq_of_mul_eq {M M' σ : Matrix Ω Ω ℂ} (hσ : σᴴ = σ) (h : M * σ = M' * σ) :
    MatrixMap.conj M σ = MatrixMap.conj M' σ := by
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply]
  calc M * σ * Mᴴ = M' * σ * Mᴴ := by rw [h]
    _ = M' * (M * σ)ᴴ := by rw [conjTranspose_mul, hσ, Matrix.mul_assoc]
    _ = M' * (M' * σ)ᴴ := by rw [h]
    _ = M' * σ * M'ᴴ := by rw [conjTranspose_mul, hσ, Matrix.mul_assoc]

/-! ## The square-root join -/

/-- **Good-to-bad to square-root form.** If a unitary `V` takes every good input in a class `ok`
to bad weight at most `r` times its trace, then for any positive semidefinite `ρ` whose good part
is in the class, `√mass_B(V ρ V†) ≤ √mass_B(ρ) + √(r tr ρ)`. -/
theorem rpow_mass_conj_le (V : Matrix Ω Ω ℂ) (hV : Vᴴ * V = 1) (bad : Ω → Prop)
    (ok : Matrix Ω Ω ℂ → Prop) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ τ : Matrix Ω Ω ℂ, τ.PosSemidef → ind bad * τ = 0 → ok τ →
      (ind bad * MatrixMap.conj V τ).trace.re ≤ r * τ.trace.re)
    {ρ : Matrix Ω Ω ℂ} (hρ : ρ.PosSemidef) (hok : ok (MatrixMap.conj (ind fun ω ↦ ¬ bad ω) ρ)) :
    ENNReal.ofReal (ind bad * MatrixMap.conj V ρ).trace.re ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (ind bad * ρ).trace.re ^ (2⁻¹ : ℝ) +
        (ENNReal.ofReal r * ENNReal.ofReal ρ.trace.re) ^ (2⁻¹ : ℝ) := by
  have hG : (ind fun ω ↦ ¬ bad ω) = 1 - ind bad := (one_sub_ind _).symm
  have hsplit : (ind bad * MatrixMap.conj V ρ).trace =
      (MatrixMap.conj (ind bad * V * ind bad + ind bad * V * ind fun ω ↦ ¬ bad ω) ρ).trace := by
    rw [← Matrix.mul_add, hG, add_sub_cancel, Matrix.mul_one, MatrixMap.conj_mul,
      LinearMap.comp_apply, ← trace_ind_mul_eq_conj]
  rw [hsplit]
  refine (MatrixMap.ofReal_trace_conj_add_rpow_le hρ _ _).trans (add_le_add ?_ ?_)
  · refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    rw [MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply,
      ← trace_ind_mul_eq_conj]
    refine (re_trace_ind_mul_le_trace _ (posSemidef_conj _ (posSemidef_conj _ hρ))).trans ?_
    rw [trace_conj_of_isometry hV]
    exact le_of_eq (congrArg Complex.re (trace_ind_mul_eq_conj bad ρ).symm)
  · rw [← ENNReal.ofReal_mul hr]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
    rw [MatrixMap.conj_mul, LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply,
      ← trace_ind_mul_eq_conj]
    set τ := MatrixMap.conj (ind fun ω ↦ ¬ bad ω) ρ
    have hτ : τ.PosSemidef := posSemidef_conj _ hρ
    have hτB : ind bad * τ = 0 := by
      simp only [τ, MatrixMap.conj_apply, ← Matrix.mul_assoc, ind_mul_ind]
      rw [show (ind fun ω ↦ bad ω ∧ ¬ bad ω) = 0 by
        rw [show (fun ω ↦ bad ω ∧ ¬ bad ω) = fun _ ↦ False from
          funext fun ω ↦ propext ⟨fun h ↦ h.2 h.1, False.elim⟩, ind_false]]
      rw [Matrix.zero_mul, Matrix.zero_mul]
    refine (h τ hτ hτB hok).trans ?_
    have hτρ : τ.trace.re ≤ ρ.trace.re := by
      rw [← trace_ind_mul_eq_conj]
      exact re_trace_ind_mul_le_trace _ hρ
    exact mul_le_mul_of_nonneg_left hτρ hr

end grade

/-! ## Framing a graded scalar estimate -/

section frame

variable {n R : Type} [Fintype n] [DecidableEq n] [Fintype R] [DecidableEq R]

/-- `trace_kronecker_conj_le` with the scalar estimate assumed only on blocks in a class `ok`. -/
theorem trace_kronecker_conj_le_of {U B₀ : Matrix n n ℂ} {r : ℝ} (ok : Matrix n n ℂ → Prop)
    (h : ∀ σ : Matrix n n ℂ, σ.PosSemidef → B₀ * σ = 0 → ok σ →
      (B₀ * MatrixMap.conj U σ).trace.re ≤ r * σ.trace.re)
    {ρ : Matrix (n × R) (n × R) ℂ} (hρ : ρ.PosSemidef)
    (hB : (B₀ ⊗ₖ (1 : Matrix R R ℂ)) * ρ = 0) (hok : ∀ r', ok (blk ρ r')) :
    ((B₀ ⊗ₖ (1 : Matrix R R ℂ)) * MatrixMap.conj (U ⊗ₖ (1 : Matrix R R ℂ)) ρ).trace.re ≤
      r * ρ.trace.re := by
  have heq : (B₀ ⊗ₖ (1 : Matrix R R ℂ)) * MatrixMap.conj (U ⊗ₖ (1 : Matrix R R ℂ)) ρ =
      ((B₀ * U) ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (Uᴴ ⊗ₖ (1 : Matrix R R ℂ)) := by
    rw [MatrixMap.conj_apply, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  rw [heq, trace_eq_sum_blk, trace_eq_sum_blk, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r' _ ↦ ?_
  rw [blk_kronecker_mul]
  have hb : B₀ * blk ρ r' = 0 := by
    have h1 := blk_kronecker_mul B₀ 1 ρ r'
    rw [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hB] at h1
    rw [← h1]
    rfl
  have h2 := h (blk ρ r') (hρ.submatrix _) hb (hok r')
  rwa [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h2

end frame

/-! ## The scalar hypotheses of a port -/

section port

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [AddCommGroup Y]
  (C : Matrix S S ℂ) (read : S → A → Y) (B : S → Prop) (g : S → ℕ)

/-- **Graded scalar fresh estimate.** A good input of the scalar port supported on grades
`≤ N` goes to bad weight at most `r` times its trace. -/
def ScalarFreshAt (N : ℕ) (r : ℝ) : Prop :=
  ∀ σ : Matrix ((A × Y) × S) ((A × Y) × S) ℂ, σ.PosSemidef →
    ind (fun x : (A × Y) × S ↦ B x.2) * σ = 0 →
      QuerySupportedOn (fun x : (A × Y) × S ↦ g x.2) (Set.Iic N) σ →
      (ind (fun x : (A × Y) × S ↦ B x.2) * MatrixMap.conj (portOp C read) σ).trace.re ≤
        r * σ.trace.re

/-- **Positive witness of a port.** A nonzero scalar entry into a bad output either reads a row of
the output's witness at the queried address, or the input is already bad. -/
def PortWitness (wit : S → Finset A) : Prop :=
  ∀ (q q' : A × Y) (s s' : S), portOp C read (q', s') (q, s) ≠ 0 → B s' → q.1 ∈ wit s' ∨ B s

/-- Wire `j` of the layer reads the table-register event exactly as the event itself. -/
theorem wireOp_indS (j : Fin P) :
    wireOp (E := E) j (ind fun x : (A × Y) × S ↦ B x.2) =
      ind fun ω : Lane P A Y E × S ↦ B ω.2 := by
  ext ω' ω
  rw [wireOp_apply, ind_apply, ind_apply]
  by_cases he : ω' = ω
  · subst he
    by_cases hb : B ω'.2 <;> simp [hb]
  · rw [ite_eq_right (c := ω' = ω ∧ B ω.2) fun h ↦ he h.1]
    split_ifs with hc h2
    · exfalso
      obtain ⟨h21, h22⟩ := Prod.mk.inj h2.1
      exact he (Prod.ext (Prod.ext (funext fun k ↦ by
        by_cases hk : k = j
        · subst hk
          exact h21
        · exact hc.2 k hk) hc.1) h22)
    · rfl
    · rfl

omit [Fintype A] [Fintype Y] [Fintype E] [Fintype S] in
theorem snd_wireEquiv_symm (j : Fin P) (x : (A × Y) × S)
    (t : ({k : Fin P // k ≠ j} → A × Y) × E) :
    ((wireEquiv (P := P) (A := A) (Y := Y) (E := E) (S := S) j).symm (x, t)).2 = x.2 := by
  have h := congrArg (fun u ↦ u.1.2)
    ((wireEquiv (P := P) (A := A) (Y := Y) (E := E) (S := S) j).apply_symm_apply (x, t))
  simpa only [wireEquiv_apply] using h

/-- **The framed graded scalar estimate** on wire `j` of a layer. -/
theorem trace_bad_conj_wireOp_le_at {N : ℕ} {r : ℝ} (hs : ScalarFreshAt C read B g N r)
    (j : Fin P) {σ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hσ : σ.PosSemidef)
    (hB : ind (fun ω : Lane P A Y E × S ↦ B ω.2) * σ = 0)
    (hσg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N) σ) :
    (ind (fun ω : Lane P A Y E × S ↦ B ω.2) *
      MatrixMap.conj (wireOp j (portOp C read)) σ).trace.re ≤ r * σ.trace.re := by
  have hσσ : σ = (σ.submatrix (wireEquiv j).symm (wireEquiv j).symm).submatrix (wireEquiv j)
      (wireEquiv j) := by
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  generalize σ.submatrix (wireEquiv j).symm (wireEquiv j).symm = σ' at hσσ
  subst hσσ
  have hσ' : σ'.PosSemidef := (posSemidef_submatrix_equiv (wireEquiv j)).mp hσ
  have hW := wireOp_indS (P := P) (A := A) (Y := Y) (E := E) (S := S) B j
  rw [← hW, wireOp, submatrix_mul_equiv] at hB
  have hB' : ((ind fun x : (A × Y) × S ↦ B x.2) ⊗ₖ
      (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) * σ' = 0 := by
    rw [show ((ind fun x : (A × Y) × S ↦ B x.2) ⊗ₖ
        (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) * σ' =
        ((((ind fun x : (A × Y) × S ↦ B x.2) ⊗ₖ
          (1 : Matrix (({k : Fin P // k ≠ j} → A × Y) × E) _ ℂ)) *
          σ').submatrix (wireEquiv j) (wireEquiv j)).submatrix (wireEquiv j).symm
          (wireEquiv j).symm by
        simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id], hB]
    ext x y
    simp
  have hok : ∀ t, QuerySupportedOn (fun x : (A × Y) × S ↦ g x.2) (Set.Iic N) (blk σ' t) := by
    intro t x' x hx
    have h := hσg ((wireEquiv j).symm (x', t)) ((wireEquiv j).symm (x, t))
    simp only [submatrix_apply, Equiv.apply_symm_apply, snd_wireEquiv_symm] at h
    exact h hx
  have key := trace_kronecker_conj_le_of (U := portOp C read)
    (B₀ := ind fun x : (A × Y) × S ↦ B x.2) _ (fun σ h1 h2 h3 ↦ hs σ h1 h2 h3) hσ' hB' hok
  rw [← hW, wireOp, wireOp, MatrixMap.conj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_mul_equiv, trace_submatrix_equiv, trace_submatrix_equiv]
  rwa [MatrixMap.conj_apply] at key

omit [Fintype A] [Fintype Y] [Fintype E] [Fintype S] in
/-- A framed call raises the grade of the table register as the scalar port does. -/
theorem growsBy_wireOp {k : ℕ} {U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ}
    (hU : GrowsBy (fun x : (A × Y) × S ↦ g x.2) k U) (j : Fin P) :
    GrowsBy (fun ω : Lane P A Y E × S ↦ g ω.2) k (wireOp j U) := by
  intro ω' ω h
  rw [wireOp_apply] at h
  split_ifs at h
  · exact hU _ _ h
  · exact absurd rfl h

/-! ## The representatives' factors -/

/-- **`W j`**: the representatives' layer restricted to wire `j`. -/
noncomputable def repW (j : Fin P) : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ :=
  layerOp C (repSet read {j})

variable {C}

theorem repW_eq (hC : C * C = 1) (j : Fin P) :
    repW (E := E) C read j =
      ind (isRep j) * wireOp j (portOp C read) + (1 - ind (isRep (E := E) (S := S) j)) :=
  repLayer_single C read hC j

theorem conjTranspose_repW (hCh : Cᴴ = C) (h2 : ∀ y : Y, y + y = 0) (j : Fin P) :
    (repW (E := E) C read j)ᴴ = repW C read j := by
  rw [repW, conjTranspose_layerOp hCh]
  congr 1
  funext a s k
  exact neg_eq_of_add_eq_zero_left (h2 _)

theorem repW_mul_self (hC : C * C = 1) (h2 : ∀ y : Y, y + y = 0) (j : Fin P) :
    repW (E := E) C read j * repW C read j = 1 := by
  rw [repW, layerOp_mul hC]
  rw [show repSet read {j} + repSet read {j} = (0 : (Fin P → A) → S → Fin P → Y) from
    funext fun a ↦ funext fun s ↦ funext fun k ↦ h2 _, layerOp_zero hC]

theorem commute_repW (hC : C * C = 1) (i j : Fin P) :
    Commute (repW (E := E) C read i) (repW C read j) :=
  layerOp_comm hC _ _

theorem prod_map_repW (hC : C * C = 1) :
    ∀ l : List (Fin P), l.Nodup →
      (l.map (repW (E := E) C read)).prod = layerOp C (repSet read l.toFinset)
  | [], _ => by
    rw [List.map_nil, List.prod_nil, List.toFinset_nil, repSet_empty, layerOp_zero hC]
  | j :: l, hl => by
    have hj : j ∉ l.toFinset := by
      rw [List.mem_toFinset]
      exact (List.nodup_cons.mp hl).1
    rw [List.map_cons, List.prod_cons, prod_map_repW hC l (List.nodup_cons.mp hl).2, repW,
      layerOp_mul hC, List.toFinset_cons, repSet_insert read hj]

/-- **The representatives' layer is the product of the `W j`.** -/
theorem prod_repW (hC : C * C = 1) :
    (List.ofFn (repW (E := E) (P := P) C read)).prod = layerOp C (repRead read) := by
  rw [List.ofFn_eq_map, prod_map_repW read hC _ (List.nodup_finRange P)]
  rw [show (List.finRange P).toFinset = Finset.univ from
    Finset.eq_univ_of_forall fun j ↦ List.mem_toFinset.mpr (List.mem_finRange j), repSet_univ]

theorem growsBy_repW (hC : C * C = 1)
    (hg : GrowsBy (fun x : (A × Y) × S ↦ g x.2) 1 (portOp C read)) (j : Fin P) :
    GrowsBy (fun ω : Lane P A Y E × S ↦ g ω.2) 1 (repW C read j) := by
  rw [repW_eq read hC, one_sub_ind]
  have h1 := growsBy_mul (growsBy_ind (g := fun ω : Lane P A Y E × S ↦ g ω.2) (isRep j))
    (growsBy_wireOp g hg j)
  rw [zero_add] at h1
  exact growsBy_add h1 ((growsBy_ind _).mono (Nat.zero_le 1))

/-- A nonzero entry of `W j` from a good input into a bad output: `j` represents its address,
and that address is in the output's witness. -/
theorem repW_ne_zero_bad (hC : C * C = 1) {wit : S → Finset A}
    (hwit : PortWitness C read B wit) {j : Fin P} {ω' ω : Lane P A Y E × S} (hω' : B ω'.2)
    (hω : ¬ B ω.2) (h : repW C read j ω' ω ≠ 0) :
    isRep j ω' ∧ addr ω'.1 j ∈ wit ω'.2 := by
  have hne : ω' ≠ ω := fun he ↦ hω (he ▸ hω')
  rw [repW_eq read hC, one_sub_ind, Matrix.add_apply, ind_apply, ite_eq_right (fun h ↦ hne h.1),
    add_zero, ind, diagonal_mul] at h
  have hr : isRep j ω' := by
    by_contra hr
    simp [hr] at h
  have hw : wireOp j (portOp C read) ω' ω ≠ 0 := fun h0 ↦ h (by rw [h0, mul_zero])
  refine ⟨hr, ?_⟩
  rw [wireOp_apply] at hw
  split_ifs at hw with hc
  · have ha : (ω'.1.1 j).1 = (ω.1.1 j).1 := keeps_portOp_addr C read _ _ hw
    rcases hwit _ _ _ _ hw hω' with hm | hb
    · change (ω'.1.1 j).1 ∈ wit ω'.2
      rw [ha]
      exact hm
    · exact absurd hb hω
  · exact absurd rfl hw

open Classical in
/-- **The pivotal count**: a bad output row receives contributions from good inputs through at
most `m` of the `W j`. -/
theorem card_repW_le (hC : C * C = 1) {wit : S → Finset A} (hwit : PortWitness C read B wit)
    {m : ℕ} (hm : ∀ s, (wit s).card ≤ m) (ω' : Lane P A Y E × S) (hω' : B ω'.2) :
    (Finset.univ.filter fun i ↦ ∃ ω : Lane P A Y E × S, ¬ B ω.2 ∧
      repW C read i ω' ω ≠ 0).card ≤ m := by
  refine le_trans (Finset.card_le_card_of_injOn (fun i ↦ addr ω'.1 i) ?_ ?_) (hm ω'.2)
  · intro i hi
    obtain ⟨ω, hω, h⟩ := (Finset.mem_filter.mp hi).2
    exact (repW_ne_zero_bad read B hC hwit hω' hω h).2
  · intro i hi i' hi' he
    obtain ⟨ω, hω, h⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨ω₁, hω₁, h₁⟩ := (Finset.mem_filter.mp hi').2
    exact eq_of_rep (repW_ne_zero_bad read B hC hwit hω' hω h).1
      (repW_ne_zero_bad read B hC hwit hω' hω₁ h₁).1 he

/-- **The graded fresh estimate of one representative factor.** -/
theorem trace_bad_conj_repW_le (hC : C * C = 1) {N : ℕ} {r : ℝ}
    (hs : ScalarFreshAt C read B g N r) (j : Fin P)
    {σ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hσ : σ.PosSemidef)
    (hB : ind (fun ω : Lane P A Y E × S ↦ B ω.2) * σ = 0)
    (hσg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N) σ) :
    (ind (fun ω : Lane P A Y E × S ↦ B ω.2) *
      MatrixMap.conj (repW C read j) σ).trace.re ≤ r * σ.trace.re := by
  set Bm := ind fun ω : Lane P A Y E × S ↦ B ω.2
  set Pj := ind (isRep (P := P) (A := A) (Y := Y) (E := E) (S := S) j)
  set V := wireOp (E := E) j (portOp C read)
  have hc : Bm * Pj = Pj * Bm := (commute_ind_ind _ _).eq
  have hmul : Bm * repW C read j * σ = Pj * Bm * V * σ := by
    rw [repW_eq read hC]
    change Bm * (Pj * V + (1 - Pj)) * σ = Pj * Bm * V * σ
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hB, hc,
      Matrix.mul_assoc Pj Bm σ, hB, Matrix.mul_zero, sub_zero, add_zero, ← Matrix.mul_assoc]
    rw [hc]
  rw [trace_ind_mul_eq_conj, ← LinearMap.comp_apply, ← MatrixMap.conj_mul,
    conj_eq_of_mul_eq hσ.isHermitian hmul, MatrixMap.conj_mul, LinearMap.comp_apply,
    MatrixMap.conj_mul, LinearMap.comp_apply, ← trace_ind_mul_eq_conj]
  refine (re_trace_ind_mul_le_trace _ (posSemidef_conj _ (posSemidef_conj _ hσ))).trans ?_
  rw [← trace_ind_mul_eq_conj]
  exact trace_bad_conj_wireOp_le_at C read B g hs j hσ hB hσg

end port

/-! ## The reads of the hardwired capacity ports -/

section reads

open _root_.Quantum.Sponge

variable {X Z M : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup X]
  [AddCommGroup Z]

/-- The lookup of the `k` port: the hardwired value, else the decompressed database entry. -/
def kRead (s : HwReg X Z M) (x : X) : Z := (s.2.1.2.1 x).getD (s.1.2.1.lookup x)

/-- The lookup of the `k'` port: the hardwired value, else the decompressed database entry. -/
def k'Read (s : HwReg X Z M) (x : X) : Z := (s.2.1.2.2 x).getD (s.1.2.2.lookup x)

variable [Fintype M] [DecidableEq M]

theorem spongeHardwired_U_k (W₀ : Hw X Z) (m₀ : M) :
    (spongeHardwired X Z W₀ m₀).U .k = portOp (compressReg X Z M) kRead :=
  rfl

theorem spongeHardwired_U_k' (W₀ : Hw X Z) (m₀ : M) :
    (spongeHardwired X Z W₀ m₀).U .k' = portOp (compressReg X Z M) k'Read :=
  rfl

end reads

end leanSphincs.QuantumGame.Parallel.Qrpm

end
