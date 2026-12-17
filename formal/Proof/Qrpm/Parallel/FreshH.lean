module

public import Proof.Qrpm.Parallel.Duplicates

@[expose] public section

/-!
# Group steps, and the local (`h`) group of a layer at bounded grade

`GroupStep V bad g N a`: for every positive semidefinite `ρ` supported on grades `≤ N`,

`√mass_B(V ρ V†) ≤ √mass_B(ρ) + a √tr ρ`.

Group steps transport along basis equivalences (`GroupStep.submatrix`) and compose, the grade
bound of the second step enlarged by the grade growth of the first and the amplitudes added
(`GroupStep.comp`). A good-to-bad bound `a²` on good inputs gives a group step of amplitude `a`
(`groupStep_of_good`).

The `h` group is local: its event is a union of cell events (`CellLocal`). This is
`Quantum.Parallel.Fresh` with the scalar estimate assumed only at grades `≤ N`
(`ScalarFreshAt`), the framed version proved on the blocks of the spectator: for `P` wires of
one port the layer `layerOp C (allRead read)` is a group step of amplitude `√(P r)`
(`groupStep_layerOp_local`), and raises the grade by at most `P` (`growsBy_layerOp_allRead`).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace leanSphincs.QuantumGame.Parallel.Qrpm

open _root_.Quantum _root_.Quantum.Parallel

/-! ## Group steps -/

section step

variable {Ω Ω' : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ω'] [DecidableEq Ω']

/-- The weight of the event `bad` in `ρ`. -/
noncomputable def mass (bad : Ω → Prop) (ρ : Matrix Ω Ω ℂ) : ENNReal :=
  ENNReal.ofReal (ind bad * ρ).trace.re

/-- **A group step**: on positive semidefinite inputs supported on grades `≤ N`, the square root
of the weight of `bad` grows by at most `a √tr ρ`. -/
def GroupStep (V : Matrix Ω Ω ℂ) (bad : Ω → Prop) (g : Ω → ℕ) (N : ℕ) (a : ℝ) : Prop :=
  ∀ ρ : Matrix Ω Ω ℂ, ρ.PosSemidef → QuerySupportedOn g (Set.Iic N) ρ →
    mass bad (MatrixMap.conj V ρ) ^ (2⁻¹ : ℝ) ≤
      mass bad ρ ^ (2⁻¹ : ℝ) + ENNReal.ofReal a * ENNReal.ofReal ρ.trace.re ^ (2⁻¹ : ℝ)

theorem ofReal_sq_rpow_inv_two {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a ^ 2) ^ (2⁻¹ : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg a) (by norm_num),
    show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq ha]

/-- **A good-to-bad bound gives a group step.** -/
theorem groupStep_of_good {V : Matrix Ω Ω ℂ} (hV : Vᴴ * V = 1) (bad : Ω → Prop) (g : Ω → ℕ)
    (N : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ τ : Matrix Ω Ω ℂ, τ.PosSemidef → ind bad * τ = 0 → QuerySupportedOn g (Set.Iic N) τ →
      (ind bad * MatrixMap.conj V τ).trace.re ≤ a ^ 2 * τ.trace.re) :
    GroupStep V bad g N a := by
  intro ρ hρ hg
  have key := rpow_mass_conj_le V hV bad (QuerySupportedOn g (Set.Iic N)) (sq_nonneg a) h hρ
    (querySupportedOn_conj_ind _ hg)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2⁻¹),
    ofReal_sq_rpow_inv_two ha] at key
  exact key

theorem ind_comp_equiv (bad : Ω' → Prop) (e : Ω ≃ Ω') :
    ind (bad ∘ e) = (ind bad).submatrix e e := by
  ext ω' ω
  by_cases h : ω' = ω
  · subst h
    by_cases hb : bad (e ω') <;> simp [ind_apply, hb]
  · simp [ind_apply, h]

theorem conj_submatrix_equiv (V ρ : Matrix Ω' Ω' ℂ) (e : Ω ≃ Ω') :
    MatrixMap.conj (V.submatrix e e) (ρ.submatrix e e) = (MatrixMap.conj V ρ).submatrix e e := by
  rw [MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]

theorem mass_submatrix (bad : Ω' → Prop) (e : Ω ≃ Ω') (ρ : Matrix Ω' Ω' ℂ) :
    mass (bad ∘ e) (ρ.submatrix e e) = mass bad ρ := by
  rw [mass, mass, ind_comp_equiv, submatrix_mul_equiv, trace_submatrix_equiv]

/-- **A group step transports along a basis equivalence.** -/
theorem GroupStep.submatrix {V : Matrix Ω' Ω' ℂ} {bad : Ω' → Prop} {g : Ω' → ℕ} {N : ℕ} {a : ℝ}
    (h : GroupStep V bad g N a) (e : Ω ≃ Ω') :
    GroupStep (V.submatrix e e) (bad ∘ e) (g ∘ e) N a := by
  intro ρ hρ hg
  have hρρ : ρ = (ρ.submatrix e.symm e.symm).submatrix e e := by
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hρ' : (ρ.submatrix e.symm e.symm).PosSemidef := hρ.submatrix _
  have hg' : QuerySupportedOn g (Set.Iic N) (ρ.submatrix e.symm e.symm) := by
    intro x y hxy
    have := hg (e.symm x) (e.symm y) hxy
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this
  have key := h _ hρ' hg'
  rw [hρρ, conj_submatrix_equiv, mass_submatrix, mass_submatrix, trace_submatrix_equiv]
  exact key

/-- **Two group steps compose**, the amplitudes adding. -/
theorem GroupStep.comp {V₁ V₂ : Matrix Ω Ω ℂ} {bad : Ω → Prop} {g : Ω → ℕ} {N k : ℕ}
    {a₁ a₂ : ℝ} (h₁ : GroupStep V₁ bad g N a₁) (h₂ : GroupStep V₂ bad g (N + k) a₂)
    (hV₁ : V₁ᴴ * V₁ = 1) (hg₁ : GrowsBy g k V₁) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    GroupStep (V₂ * V₁) bad g N (a₁ + a₂) := by
  intro ρ hρ hg
  have hρ₁ := posSemidef_conj V₁ hρ
  have k₁ := h₁ ρ hρ hg
  have k₂ := h₂ _ hρ₁ (querySupportedOn_conj hg₁ hg)
  rw [MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [trace_conj_of_isometry hV₁] at k₂
  refine k₂.trans ?_
  rw [ENNReal.ofReal_add ha₁ ha₂, add_mul, ← add_assoc]
  exact add_le_add_left k₁ _

end step

/-! ## The local group at bounded grade -/

section local_

variable {P : ℕ} {A Y E S : Type} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S] [AddCommGroup Y]
  (C : Matrix S S ℂ) (read : S → A → Y) (bad : A → S → Prop) (g : S → ℕ)

theorem growsBy_subOp :
    GrowsBy (fun ω : Lane P A Y E × S ↦ g ω.2) 0 (subOp (P := P) (A := A) (Y := Y) (E := E)) := by
  intro ω' ω h
  have he := congrArg Prod.snd (keeps_subOp ω ω' h)
  simp only at he
  show g ω'.2 ≤ g ω.2 + 0
  rw [he, add_zero]

theorem growsBy_serialOp {U : Matrix ((A × Y) × S) ((A × Y) × S) ℂ}
    (hU : GrowsBy (fun x : (A × Y) × S ↦ g x.2) 1 U) :
    ∀ k, GrowsBy (fun ω : Lane P A Y E × S ↦ g ω.2) k (serialOp (P := P) (E := E) U k)
  | 0 => by
    rw [serialOp]
    exact growsBy_one
  | k + 1 => by
    rw [serialOp, add_comm]
    refine growsBy_mul ?_ (growsBy_serialOp hU k)
    split_ifs
    · exact growsBy_wireOp g hU _
    · exact growsBy_one.mono (Nat.zero_le 1)

/-- **A layer of `P` calls raises the grade by at most `P`.** -/
theorem growsBy_layerOp_allRead {C : Matrix S S ℂ} (hC : C * C = 1)
    (hg : GrowsBy (fun x : (A × Y) × S ↦ g x.2) 1 (portOp C read)) :
    GrowsBy (fun ω : Lane P A Y E × S ↦ g ω.2) P (layerOp C (allRead read)) := by
  rw [← serialOp_portOp_full hC read]
  exact growsBy_serialOp g hg P

/-- **One call per distinct address, graded.** For a good input `τ` supported on grades `≤ N`
the representatives' layer `Ṽ` has `tr (B Ṽ τ Ṽ†) ≤ r Σ_j tr (Π_j τ)`. -/
theorem trace_bad_conj_repLayer_le_at (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {N : ℕ} {r : ℝ}
    (hs : ScalarFreshAt C read (fun s ↦ ∃ z, bad z s) g N r)
    {τ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hτ : τ.PosSemidef)
    (hB : ind (badEv bad) * τ = 0)
    (hτg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N) τ) :
    (ind (badEv bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re ≤
      r * ∑ j, (ind (isRep j) * τ).trace.re := by
  have hunit : ∀ c : (Fin P → A) → S → Fin P → Y,
      (layerOp (E := E) C c)ᴴ * layerOp C c = 1 := conjTranspose_layerOp_mul_self hC hCh
  have hN : (ind (offBad (P := P) (Y := Y) (E := E) bad) *
      MatrixMap.conj (layerOp C (repRead read)) τ).trace.re = 0 := by
    have hcomm : Commute (ind (offBad (P := P) (Y := Y) (E := E) bad))
        (layerOp (P := P) (E := E) C (repRead read)) := by
      rw [← repSet_univ]
      exact commute_layerOp_repSet C read hC _ fun k _ ↦ commute_offBad_layer C read bad hC hloc k
    have h := trace_mul_conj_mul_of_commute hcomm (hunit _)
      (W := (1 : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ)) τ
    rw [Matrix.mul_one] at h
    have hz : ind (offBad (P := P) (Y := Y) (E := E) bad) * τ = 0 := by
      have hNB : ind (offBad (P := P) (Y := Y) (E := E) bad) =
          ind (offBad (P := P) (Y := Y) (E := E) bad) *
            ind (badEv (P := P) (Y := Y) (E := E) bad) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ ⟨fun h ↦ ⟨h, h.elim fun z hz ↦ ⟨z, hz.2⟩⟩, fun h ↦ h.1⟩
      rw [hNB, Matrix.mul_assoc, hB, Matrix.mul_zero]
    rw [h, MatrixMap.conj_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hz,
      Matrix.trace_zero, Complex.zero_re]
  have hj : ∀ j, (ind (repBad (P := P) (Y := Y) (E := E) bad j) *
      MatrixMap.conj (layerOp C (repRead read)) τ).trace.re ≤
        r * (ind (isRep j) * τ).trace.re := by
    intro j
    have hV : layerOp (E := E) C (repRead read) =
        layerOp C (repSet read (Finset.univ.erase j)) * layerOp C (repSet read {j}) := by
      calc layerOp (E := E) C (repRead read)
          = layerOp C (repSet read (insert j (Finset.univ.erase j))) := by
            rw [Finset.insert_erase (Finset.mem_univ j), repSet_univ]
        _ = _ := layerOp_repSet_insert C read hC (Finset.notMem_erase j _)
    have hcomm : Commute (ind (repBad (P := P) (Y := Y) (E := E) bad j))
        (layerOp (E := E) C (repSet read (Finset.univ.erase j))) :=
      commute_layerOp_repSet C read hC _ fun k hk ↦
        commute_repBad_layer C read bad hC hloc (Finset.ne_of_mem_erase hk)
    have hQW : ind (repBad (P := P) (Y := Y) (E := E) bad j) * layerOp C (repSet read {j}) =
        ind (wireBad bad j) * (wireOp j (portOp C read) * ind (isRep j)) := by
      have hQP : ind (repBad (P := P) (Y := Y) (E := E) bad j) * ind (isRep j) =
          ind (repBad bad j) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
      have hQ : ind (repBad (P := P) (Y := Y) (E := E) bad j) =
          ind (wireBad bad j) * ind (isRep j) := by
        rw [ind_mul_ind]
        exact ind_congr fun ω ↦ and_comm
      rw [repLayer_single C read hC, Matrix.mul_add, ← Matrix.mul_assoc, hQP, Matrix.mul_sub,
        Matrix.mul_one, hQP, sub_self, add_zero, hQ, Matrix.mul_assoc]
      exact congrArg (ind (wireBad bad j) * ·)
        (commute_ind_wireOp_addr C read j fun a ↦ rep a j = j).eq
    set σ := MatrixMap.conj (ind (isRep (E := E) (S := S) j)) τ
    have hσ : σ.PosSemidef := posSemidef_conj _ hτ
    have hσB : ind (badEv bad) * σ = 0 := by
      have hc : Commute (ind (badEv (P := P) (Y := Y) (E := E) bad)) (ind (isRep j)) :=
        commute_ind_ind _ _
      simp only [σ, MatrixMap.conj_apply, ← Matrix.mul_assoc, hc.eq]
      rw [Matrix.mul_assoc (ind (isRep j)), hB, Matrix.mul_zero, Matrix.zero_mul]
    have hσg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N) σ :=
      querySupportedOn_conj_ind _ hτg
    rw [hV, trace_mul_conj_mul_of_commute hcomm (hunit _), trace_ind_mul_eq_conj,
      ← LinearMap.comp_apply, ← MatrixMap.conj_mul, hQW, MatrixMap.conj_mul,
      LinearMap.comp_apply, MatrixMap.conj_mul, LinearMap.comp_apply, ← trace_ind_mul_eq_conj]
    have hσtr : σ.trace = (ind (isRep j) * τ).trace := (trace_ind_mul_eq_conj _ _).symm
    rw [← hσtr]
    exact (re_trace_ind_mul_le (fun ω h ↦ ⟨_, h⟩) (posSemidef_conj _ hσ)).trans
      (trace_bad_conj_wireOp_le_at C read (fun s ↦ ∃ z, bad z s) g hs j hσ hσB hσg)
  calc (ind (badEv bad) * MatrixMap.conj (layerOp C (repRead read)) τ).trace.re
      ≤ (ind (offBad (P := P) (Y := Y) (E := E) bad) *
            MatrixMap.conj (layerOp C (repRead read)) τ).trace.re +
          ∑ j, (ind (repBad (P := P) (Y := Y) (E := E) bad j) *
            MatrixMap.conj (layerOp C (repRead read)) τ).trace.re :=
        re_trace_ind_mul_le_sum (badEv_cover bad) (posSemidef_conj _ hτ)
    _ ≤ 0 + ∑ j, r * (ind (isRep j) * τ).trace.re :=
        add_le_add hN.le (Finset.sum_le_sum fun j _ ↦ hj j)
    _ = r * ∑ j, (ind (isRep j) * τ).trace.re := by rw [zero_add, Finset.mul_sum]

/-- **The good-to-bad block of a local layer, graded**: `tr (B V τ V†) ≤ P r tr τ`. -/
theorem trace_badEv_conj_layerOp_le_at (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ScalarFreshAt C read (fun s ↦ ∃ z, bad z s) g N r)
    {τ : Matrix (Lane P A Y E × S) (Lane P A Y E × S) ℂ} (hτ : τ.PosSemidef)
    (hB : ind (badEv bad) * τ = 0)
    (hτg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N) τ) :
    (ind (badEv bad) * MatrixMap.conj (layerOp C (allRead read)) τ).trace.re ≤
      P * r * τ.trace.re := by
  have hF := subOp_mul_layerOp_allRead (P := P) (E := E) C read
  have hV : layerOp (E := E) C (allRead (P := P) read) =
      (subOp (S := S))ᴴ * (layerOp C (repRead read) * subOp) := by
    calc layerOp (E := E) C (allRead (P := P) read)
        = (subOp (S := S))ᴴ * subOp * layerOp C (allRead read) := by
          rw [conjTranspose_subOp_mul_self, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hF]
  have hc := commute_badEv_subOp (P := P) (Y := Y) (E := E) (S := S) bad
  have hc' : Commute (ind (badEv (P := P) (Y := Y) (E := E) bad)) (subOp (S := S))ᴴ := by
    have h := congrArg conjTranspose hc.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_ind] at h
    exact h.symm
  have hFτ : (MatrixMap.conj (subOp (S := S)) τ).PosSemidef := posSemidef_conj _ hτ
  have hFB : ind (badEv bad) * MatrixMap.conj (subOp (S := S)) τ = 0 := by
    rw [MatrixMap.conj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc
      subOp, hB, Matrix.mul_zero, Matrix.zero_mul]
  have hFg : QuerySupportedOn (fun ω : Lane P A Y E × S ↦ g ω.2) (Set.Iic N)
      (MatrixMap.conj (subOp (S := S)) τ) := by
    have h := querySupportedOn_conj (growsBy_subOp (P := P) (A := A) (Y := Y) (E := E) g) hτg
    rwa [Nat.add_zero] at h
  rw [hV, trace_mul_conj_mul_of_commute hc' (by
      rw [conjTranspose_conjTranspose]; exact subOp_mul_conjTranspose_self),
    MatrixMap.conj_mul, LinearMap.comp_apply]
  refine (trace_bad_conj_repLayer_le_at C read bad g hC hCh hloc hs hFτ hFB hFg).trans ?_
  have hsum : ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) *
      MatrixMap.conj (subOp (S := S)) τ).trace.re ≤ P * τ.trace.re := by
    calc ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) *
          MatrixMap.conj (subOp (S := S)) τ).trace.re
        ≤ ∑ _j : Fin P, (MatrixMap.conj (subOp (S := S)) τ).trace.re :=
          Finset.sum_le_sum (f := fun j ↦ (ind (isRep (Y := Y) (E := E) (S := S) j) *
            MatrixMap.conj (subOp (S := S)) τ).trace.re) fun j _ ↦
              re_trace_ind_mul_le_trace _ hFτ
      _ = P * τ.trace.re := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            trace_conj_of_isometry conjTranspose_subOp_mul_self]
  calc r * ∑ j : Fin P, (ind (isRep (Y := Y) (E := E) (S := S) j) *
        MatrixMap.conj (subOp (S := S)) τ).trace.re
      ≤ r * (P * τ.trace.re) := mul_le_mul_of_nonneg_left hsum hr
    _ = P * r * τ.trace.re := by ring

/-- **The local group step**: `P` calls of a cell-local port at grades `≤ N` form a group step of
amplitude `√(P r)`. -/
theorem groupStep_layerOp_local (hC : C * C = 1) (hCh : Cᴴ = C)
    (hloc : CellLocal C read bad) {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hs : ScalarFreshAt C read (fun s ↦ ∃ z, bad z s) g N r) :
    GroupStep (layerOp (P := P) (E := E) C (allRead read)) (fun ω ↦ ∃ z, bad z ω.2)
      (fun ω ↦ g ω.2) N √(P * r) := by
  refine groupStep_of_good (conjTranspose_layerOp_mul_self hC hCh _) _ _ N (Real.sqrt_nonneg _)
    fun τ hτ hB hτg ↦ ?_
  rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg P) hr)]
  exact trace_badEv_conj_layerOp_le_at C read bad g hC hCh hloc hr hs hτ hB hτg

end local_

end leanSphincs.QuantumGame.Parallel.Qrpm

end
