module

public import Proof.Quantum.Stopped.Comparison
public import Proof.Quantum.Stopped.Costs
public import Proof.Quantum.Private.MemoTable
public import Proof.Quantum.Games.Hybrid
public import QuantumFoundations.MatrixMap.Kraus

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix MeasureTheory Stopped _root_.Quantum _root_.Quantum.Xmss.Hybrid
open scoped ENNReal ComplexOrder

variable {A ι : Type} [Fintype A] {B : ι → Type} [∀ i, Fintype (B i)]

noncomputable def wt (ρ : SubState A) := ENNReal.ofReal ρ.matrix.trace.re

theorem sumPost (d : DSubInstrument A ι B) (ρ : SubState A) :
    ∑' i, wt (d.post ρ i) ≤ wt ρ :=
  d.isCPTNIFamily.tsum_ofReal_trace_re_le ρ.posSemidef

variable [DecidableEq A]

/-- The unnormalized good branch. There is no read of the database in the
original protocol; only the comparison experiment makes this projection. -/
noncomputable def retain (G : Set A) (ρ : SubState A) : SubState A where
  matrix := MatrixMap.conj (setProj G) ρ.matrix
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_re_le_one := by
    apply ENNReal.ofReal_le_one.mp
    rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
      ofReal_trace_setProj_mul _ ρ.posSemidef]
    exact (diagMass_le _ ρ.posSemidef).trans (ENNReal.ofReal_le_one.mpr ρ.trace_re_le_one)

theorem wt_retain (G : Set A) (ρ : SubState A) : wt (retain G ρ) = diagMass G ρ.matrix := by
  unfold wt retain
  dsimp only
  rw [MatrixMap.trace_conj_apply, conjTranspose_setProj, setProj_mul_self,
    ofReal_trace_setProj_mul _ ρ.posSemidef]

theorem retain_le (G : Set A) (ρ : SubState A) : wt (retain G ρ) ≤ wt ρ := by
  rw [wt_retain]
  exact diagMass_le _ ρ.posSemidef

theorem retain_supp {Λ : Type} {g : A → Λ} {C : Set Λ} (G : Set A) {ρ : SubState A}
    (h : QuerySupportedOn g C ρ.matrix) : QuerySupportedOn g C (retain G ρ).matrix := by
  refine h.conj ?_
  intro i j hij hj
  by_cases he : i = j
  · exact he.symm ▸ hj
  · exact (hij (diagonal_apply_ne _ he)).elim

theorem proj_sum (G : Set A) : setProj G + setProj Gᶜ = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; by_cases hi : i ∈ G <;> simp [setProj, hi]
  · simp [setProj, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem branch_split (d : DSubInstrument A ι B) (i : ι) (G : Set A) (ρ : SubState A) :
    wt (d.post ρ i) ^ (2⁻¹ : ℝ) ≤ wt (d.post (retain G ρ) i) ^ (2⁻¹ : ℝ) +
      wt (d.post (retain Gᶜ ρ) i) ^ (2⁻¹ : ℝ) := by
  obtain ⟨K,hK⟩ := d.exists_kraus_branch i
  have hk (σ : SubState A) : wt (d.post σ i) = ∑' j, leafW (K j) σ.matrix := by
    rw [wt, DSubInstrument.matrix_post, hK, LinearMap.sum_apply, trace_sum, Complex.re_sum,
      tsum_fintype]
    simp only [leafW, MatrixMap.conj_apply]
    exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      (σ.posSemidef.mul_mul_conjTranspose_same (K j)).trace_re_nonneg
  rw [hk, hk, hk]
  refine rpow_inv_two_tsum_le_of_le_add fun j ↦ ?_
  have h := MatrixMap.ofReal_trace_conj_add_rpow_le ρ.posSemidef (K j * setProj G)
    (K j * setProj Gᶜ)
  rw [← Matrix.mul_add, proj_sum, Matrix.mul_one] at h
  dsimp only [retain]
  rw [leafW_conj, leafW_conj]
  exact h

/-- Event amplitude removed by one cut. This holds also for countably supported
measurements over infinite outcome types and for trace-decreasing continuations. -/
theorem split [MeasurableSpace ι] (d : DSubInstrument A ι B) (G : Set A) (ρ : SubState A)
    {E : Set ι} (hE : MeasurableSet E) :
    (d.outcomeMeasure ρ E) ^ (2⁻¹ : ℝ) ≤ (d.outcomeMeasure (retain G ρ) E) ^ (2⁻¹ : ℝ) +
      diagMass Gᶜ ρ.matrix ^ (2⁻¹ : ℝ) := by
  rw [← wt_retain, DSubInstrument.outcomeMeasure_apply _ _ hE,
    DSubInstrument.outcomeMeasure_apply _ _ hE]
  refine le_trans ?_ (add_le_add le_rfl (Compare.root_mono (sumPost d (retain Gᶜ ρ))))
  refine rpow_inv_two_tsum_le_of_le_add fun i ↦ ?_
  by_cases hi : i ∈ E
  · simp only [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    exact branch_split d i G ρ
  · simp [hi]

end leanSphincs.QuantumGame.StaticWave.Cut
