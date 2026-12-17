module

public import Proof.Quantum.StaticWave.Diagonal

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix _root_.Quantum _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable {N X : Type} [Fintype N] [DecidableEq N] {σ : Matrix N N ℂ}

theorem zero_column (h : σ.PosSemidef) {b : N} (hb : σ b b = 0) (a : N) : σ a b = 0 := by
  have hz : σ *ᵥ Pi.single b 1 = 0 := by
    apply h.dotProduct_mulVec_zero_iff.mp
    rw [show star (Pi.single b 1 : N → ℂ) = Pi.single b 1 by
      funext i; by_cases e : i = b <;> simp [e]]
    rw [single_dotProduct, mulVec_single, MulOpposite.op_one, one_smul, one_mul]
    exact hb
  rw [mulVec_single, MulOpposite.op_one, one_smul] at hz
  exact congrFun hz a

theorem support_of_mass {q : N → X} {F : Set X} (h : σ.PosSemidef)
    (hm : diagMass (q ⁻¹' Fᶜ) σ = 0) : QuerySupportedOn q F σ := by
  have off (b : N) (hb : q b ∉ F) (a : N) : σ a b = 0 := by
    refine zero_column h ?_ a
    unfold diagMass at hm
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ zero_le (α := ℝ≥0∞))).mp hm b
      (Finset.mem_univ _)
    rw [Set.indicator_of_mem (show b ∈ q ⁻¹' Fᶜ from hb), ENNReal.ofReal_eq_zero] at e
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (h.diag_nonneg (i := b))
    exact Complex.ext (le_antisymm e hr) hi.symm
  intro a b hab
  refine ⟨Classical.byContradiction fun ha ↦ hab ?_,
    Classical.byContradiction fun hb ↦ hab (off b hb a)⟩
  rw [← h.isHermitian.apply a b, off a ha, star_zero]

omit [DecidableEq N] in
theorem mass_of_support {q : N → X} {F : Set X} (h : QuerySupportedOn q F σ) :
    diagMass (q ⁻¹' Fᶜ) σ = 0 := by
  unfold diagMass
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : σ a a = 0
  · simp [Set.indicator, ha]
  · exact Set.indicator_of_notMem (show a ∉ q ⁻¹' Fᶜ from fun hm ↦ hm (h a a ha).1) _

variable {Y : Type} [Fintype Y]

omit [DecidableEq N] in
theorem support_conj {L : Matrix Y N ℂ} {F G : Set X} {q : N → X} {r : Y → X}
    (h : QuerySupportedOn q F σ) (hl : ∀ a b, L a b ≠ 0 → q b ∈ F → r a ∈ G) :
    QuerySupportedOn r G (MatrixMap.conj L σ) := by
  intro a b hn
  rw [MatrixMap.conj_apply, Matrix.mul_apply] at hn
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hi,hb⟩ := mul_ne_zero_iff.mp hj
  rw [Matrix.mul_apply] at hi
  obtain ⟨i,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨ha,hσ⟩ := mul_ne_zero_iff.mp he
  rw [conjTranspose_apply, star_ne_zero] at hb
  exact ⟨hl a i ha (h i j hσ).1,hl b j hb (h i j hσ).2⟩

end leanSphincs.QuantumGame.StaticWave.Cut
