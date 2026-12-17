module

public import Proof.Quantum.StaticWave.Project

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix Stopped _root_.Quantum _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable {A ι : Type} [Fintype A] {Y : ι → Type} [∀ i, Fintype (Y i)]

/-- Two substates are ε-twins when they come from one positive source `D` through two
finite Kraus ensembles whose operatorwise differences carry total weight at most `ε`. -/
def Twin (ρ σ : SubState A) (ε : ℝ≥0∞) : Prop :=
  ∃ (N J : Type) (_ : Fintype N) (_ : Fintype J) (D : Matrix N N ℂ) (K L : J → Matrix A N ℂ),
    D.PosSemidef ∧ ρ.matrix = ∑ j, MatrixMap.conj (K j) D ∧
      σ.matrix = ∑ j, MatrixMap.conj (L j) D ∧ ∑ j, leafW (K j - L j) D ≤ ε

section kraus

variable {N M J : Type} [Fintype N] [Fintype M] [Fintype J] {D : Matrix N N ℂ}

theorem conj_psd (hD : D.PosSemidef) (K : Matrix M N ℂ) : (MatrixMap.conj K D).PosSemidef :=
  hD.mul_mul_conjTranspose_same K

theorem leafW_neg (X : Matrix M N ℂ) (D : Matrix N N ℂ) : leafW (-X) D = leafW X D := by
  simp [leafW, MatrixMap.conj_apply]

theorem ofReal_trace_sum_conj (hD : D.PosSemidef) (K : J → Matrix M N ℂ) :
    ENNReal.ofReal (∑ j, MatrixMap.conj (K j) D).trace.re = ∑ j, leafW (K j) D := by
  rw [trace_sum, Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (conj_psd hD (K j)).trace_re_nonneg

theorem leafW_sum {M' : Type} [Fintype M'] (hD : D.PosSemidef) (K : Matrix M' M ℂ)
    (P : J → Matrix M N ℂ) :
    leafW K (∑ j, MatrixMap.conj (P j) D) = ∑ j, leafW (K * P j) D := by
  have h : MatrixMap.conj K (∑ j, MatrixMap.conj (P j) D) = ∑ j, MatrixMap.conj (K * P j) D := by
    simp only [map_sum, MatrixMap.conj_mul, LinearMap.comp_apply]
  rw [leafW, h, ofReal_trace_sum_conj hD]

end kraus

theorem Twin.refl (ρ : SubState A) : Twin ρ ρ 0 := by
  classical
  exact ⟨A, Unit, inferInstance, inferInstance, ρ.matrix, fun _ ↦ 1, fun _ ↦ 1, ρ.posSemidef,
    by simp, by simp, by simp [leafW]⟩

theorem Twin.mono {ρ σ : SubState A} {ε ε' : ℝ≥0∞} (h : Twin ρ σ ε) (he : ε ≤ ε') :
    Twin ρ σ ε' := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  exact ⟨N, J, inferInstance, inferInstance, D, K, L, hD, hρ, hσ, hε.trans he⟩

theorem Twin.wt {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) :
    Cut.wt σ ^ (2⁻¹ : ℝ) ≤ Cut.wt ρ ^ (2⁻¹ : ℝ) + ε ^ (2⁻¹ : ℝ) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  rw [Cut.wt, Cut.wt, hρ, hσ, ofReal_trace_sum_conj hD, ofReal_trace_sum_conj hD]
  have hj (j : J) : leafW (L j) D ^ (2⁻¹ : ℝ) ≤
      leafW (K j) D ^ (2⁻¹ : ℝ) + leafW (L j - K j) D ^ (2⁻¹ : ℝ) := by
    have h := MatrixMap.ofReal_trace_conj_add_rpow_le hD (K j) (L j - K j)
    rw [add_sub_cancel] at h
    exact h
  have key := rpow_inv_two_tsum_le_of_le_add hj
  simp only [tsum_fintype] at key
  refine key.trans (add_le_add le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
  refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ ↦ ?_) hε
  rw [← neg_sub, leafW_neg]

section retain

variable [DecidableEq A]

theorem leafW_setProj (S : Set A) {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    leafW (setProj S) M = diagMass S M := by
  rw [leafW, MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
    ofReal_trace_setProj_mul _ hM]

theorem setProj_compl_mul (G : Set A) : setProj Gᶜ * setProj G = 0 := by
  ext i j
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ G <;> simp [setProj, hi]
  · simp [setProj, diagonal_apply_ne _ h]

theorem leafW_split {N : Type} [Fintype N] (G : Set A) (X : Matrix A N ℂ)
    {D : Matrix N N ℂ} (hD : D.PosSemidef) :
    leafW X D = leafW (setProj G * X) D + leafW (setProj Gᶜ * X) D := by
  have hP (S : Set A) : (setProj S * X)ᴴ * (setProj S * X) = Xᴴ * setProj S * X := by
    rw [conjTranspose_mul, conjTranspose_setProj, Matrix.mul_assoc, ← Matrix.mul_assoc (setProj S),
      setProj_mul_self, Matrix.mul_assoc]
  have ht : (MatrixMap.conj X D).trace = (MatrixMap.conj (setProj G * X) D).trace +
      (MatrixMap.conj (setProj Gᶜ * X) D).trace := by
    rw [MatrixMap.trace_conj_apply, MatrixMap.trace_conj_apply, MatrixMap.trace_conj_apply, hP, hP,
      ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, proj_sum, Matrix.mul_one]
  unfold leafW
  rw [ht, Complex.add_re]
  exact ENNReal.ofReal_add (conj_psd hD _).trace_re_nonneg (conj_psd hD _).trace_re_nonneg

/-- Projecting the second twin costs the mass of the unprojected first twin outside `G`. -/
theorem Twin.retain {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) (G : Set A) :
    Twin ρ (Cut.retain G σ) (ε + diagMass Gᶜ ρ.matrix) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, J, inferInstance, inferInstance, D, K, fun j ↦ setProj G * L j, hD, hρ, ?_, ?_⟩
  · change MatrixMap.conj _ σ.matrix = _
    rw [hσ, map_sum]
    simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · have hs (j : J) : leafW (K j - setProj G * L j) D =
        leafW (setProj G * (K j - L j)) D + leafW (setProj Gᶜ * K j) D := by
      rw [leafW_split G (K j - setProj G * L j) hD]
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, setProj_mul_self, setProj_compl_mul,
        Matrix.zero_mul, sub_zero]
    simp only [hs, Finset.sum_add_distrib]
    refine add_le_add ((Finset.sum_le_sum fun j _ ↦ ?_).trans hε) (le_of_eq ?_)
    · rw [← leafW_conj, leafW_setProj (M := MatrixMap.conj (K j - L j) D) _ (conj_psd hD _)]
      exact diagMass_le _ (conj_psd hD _)
    · rw [← leafW_sum hD, ← hρ, leafW_setProj _ ρ.posSemidef]

/-- Projecting both twins by the same projector costs nothing. -/
theorem Twin.both {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) (G : Set A) :
    Twin (Cut.retain G ρ) (Cut.retain G σ) ε := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨N, J, inferInstance, inferInstance, D, fun j ↦ setProj G * K j,
    fun j ↦ setProj G * L j, hD, ?_, ?_, (Finset.sum_le_sum fun j _ ↦ ?_).trans hε⟩
  · change MatrixMap.conj _ ρ.matrix = _
    rw [hρ, map_sum]
    simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · change MatrixMap.conj _ σ.matrix = _
    rw [hσ, map_sum]
    simp only [MatrixMap.conj_mul, LinearMap.comp_apply]
  · rw [← Matrix.mul_sub, ← leafW_conj,
      leafW_setProj (M := MatrixMap.conj (K j - L j) D) _ (conj_psd hD _)]
    exact diagMass_le _ (conj_psd hD _)

end retain

/-- Twins stay twins branchwise after an instrument, with the error split over outcomes. -/
theorem Twin.post {ρ σ : SubState A} {ε : ℝ≥0∞} (h : Twin ρ σ ε) (d : DSubInstrument A ι Y) :
    ∃ e : ι → ℝ≥0∞, (∑' i, e i) ≤ ε ∧ ∀ i, Twin (d.post ρ i) (d.post σ i) (e i) := by
  obtain ⟨N, J, _, _, D, K, L, hD, hρ, hσ, hε⟩ := h
  refine ⟨fun i ↦ ∑ j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re,
    ?_, fun i ↦ ?_⟩
  · calc ∑' i, ∑ j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re
        = ∑' i, ∑' j, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re := by
          simp only [tsum_fintype]
      _ = ∑' j, ∑' i, ENNReal.ofReal (d.branch i (MatrixMap.conj (K j - L j) D)).trace.re :=
          tsum_comm
      _ ≤ ∑' j, leafW (K j - L j) D :=
          tsum_le_tsum fun j ↦ d.isCPTNIFamily.tsum_ofReal_trace_re_le (conj_psd hD _)
      _ = ∑ j, leafW (K j - L j) D := tsum_fintype _
      _ ≤ ε := hε
  obtain ⟨M, hM⟩ := d.exists_kraus_branch i
  have hb (P : J → Matrix A N ℂ) :
      d.branch i (∑ j, MatrixMap.conj (P j) D) =
        ∑ p : (Y i × A) × J, MatrixMap.conj (M p.1 * P p.2) D := by
    rw [Fintype.sum_prod_type, hM, LinearMap.sum_apply]
    simp only [map_sum, MatrixMap.conj_mul, LinearMap.comp_apply]
  refine ⟨N, (Y i × A) × J, inferInstance, inferInstance, D, fun p ↦ M p.1 * K p.2,
    fun p ↦ M p.1 * L p.2, hD, by rw [DSubInstrument.matrix_post, hρ, hb],
    by rw [DSubInstrument.matrix_post, hσ, hb], le_of_eq ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hM, LinearMap.sum_apply, ofReal_trace_sum_conj (conj_psd hD _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [leafW_conj, Matrix.mul_sub]

end leanSphincs.QuantumGame.StaticWave.Cut
