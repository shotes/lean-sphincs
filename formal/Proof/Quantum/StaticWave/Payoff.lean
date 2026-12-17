module

public import Proof.Quantum.StaticWave.PrefixCut

@[expose] public section

namespace leanSphincs.QuantumGame.StaticWave.Cut

open Matrix IPFunctor Stopped Private _root_.Quantum _root_.Quantum.QuantumRuntime
  _root_.Quantum.Xmss.Hybrid _root_.Quantum.Sponge _root_.Quantum.Xmss.Assembly
open scoped ENNReal ComplexOrder

variable {A J ι : Type} [Fintype A] [Fintype J] {Y : ι → Type} [∀ i, Fintype (Y i)]

/-- Positive quadratic weights of an unnormalized input. Branches need not form
finite sets: in particular a signing reply is an option of an arbitrary list. -/
inductive Weight (A : Type) [Fintype A] : (SubState A → ℝ≥0∞) → Prop
  | leaf {J : Type} [Fintype J] (K : Matrix J A ℂ) : Weight A (fun ρ ↦ leafW K ρ.matrix)
  | mul (c : ℝ≥0∞) {f} : Weight A f → Weight A (fun ρ ↦ c * f ρ)
  | sum {ι : Type} {f : ι → SubState A → ℝ≥0∞} :
      (∀ i, Weight A (f i)) → Weight A (fun ρ ↦ ∑' i, f i ρ)

variable {f : SubState A → ℝ≥0∞}

theorem Weight.average [Fintype ι] {k : ι → SubState A → ℝ≥0∞} (h : ∀ i, Weight A (k i)) :
    Weight A (fun ρ ↦ avg fun i ↦ k i ρ) := by
  simpa only [avg, tsum_fintype] using (Weight.sum h).mul (Fintype.card ι : ℝ≥0∞)⁻¹

theorem Weight.branch (d : DSubInstrument J ι Y) (i : ι) {g : SubState (Y i) → ℝ≥0∞}
    (hg : Weight (Y i) g) : Weight J (fun ρ ↦ g (d.post ρ i)) := by
  induction hg with
  | leaf K =>
    obtain ⟨L,hL⟩ := d.exists_kraus_branch i
    have he (ρ : SubState J) : leafW K (d.post ρ i).matrix = ∑' j, leafW (K * L j) ρ.matrix := by
      rw [DSubInstrument.matrix_post, hL, LinearMap.sum_apply]
      simpa only [tsum_fintype, leafW_conj] using
        leafW_tsum K (hasSum_fintype fun j ↦ MatrixMap.conj (L j) ρ.matrix).summable
          (fun j ↦ ρ.posSemidef.mul_mul_conjTranspose_same (L j))
    simp only [he]
    exact .sum (f := fun j ρ ↦ leafW (K * L j) ρ.matrix) fun j ↦ .leaf _
  | mul c _ ih => exact .mul c ih
  | sum h ih => exact .sum ih

theorem Weight.instrument (d : DSubInstrument J ι Y) (k : ∀ i, SubState (Y i) → ℝ≥0∞)
    (h : ∀ i, Weight (Y i) (k i)) : Weight J (fun ρ ↦ ∑' i, k i (d.post ρ i)) :=
  .sum (f := fun i ρ ↦ k i (d.post ρ i)) (fun i ↦ (h i).branch d i)

theorem Weight.total : Weight A wt := by
  classical
  have h : wt (A := A) = fun ρ ↦ leafW (1 : Matrix A A ℂ) ρ.matrix := by
    funext ρ
    simp [wt, leafW]
  rw [h]
  exact .leaf _

theorem Weight.outcome [MeasurableSpace ι] (d : DSubInstrument J ι Y) {W : Set ι}
    (hW : MeasurableSet W) : Weight J (fun ρ ↦ d.outcomeMeasure ρ W) := by
  have he (ρ : SubState J) : d.outcomeMeasure ρ W = ∑' i, W.indicator 1 i * wt (d.post ρ i) := by
    rw [DSubInstrument.outcomeMeasure_apply _ _ hW]
    exact tsum_congr fun i ↦ mul_comm _ _
  simp only [he]
  exact .sum (f := fun i ρ ↦ W.indicator 1 i * wt (d.post ρ i)) fun i ↦
    .mul _ (Weight.total.branch d i)

theorem Weight.restrict [DecidableEq A] (h : Weight A f) (G : Set A) :
    Weight A (fun ρ ↦ f (retain G ρ)) := by
  induction h with
  | leaf K =>
    simp only [retain, leafW_conj]
    exact .leaf _
  | mul c _ ih => exact .mul c ih
  | sum _ ih => exact .sum ih

theorem Weight.distribute (h : Weight A f) (ρ : SubState A) (σ : ι → SubState A)
    (hs : Summable fun i ↦ (σ i).matrix) (he : ρ.matrix = ∑' i, (σ i).matrix) :
    f ρ = ∑' i, f (σ i) := by
  induction h with
  | leaf K => simpa only [he] using leafW_tsum K hs (fun i ↦ (σ i).posSemidef)
  | mul c _ ih => simp only [ih, ENNReal.tsum_mul_left]
  | sum _ ih => simp_rw [ih]; exact tsum_comm

theorem Weight.finite [Fintype ι] (h : Weight A f) (ρ : SubState A) (σ : ι → SubState A)
    (he : ρ.matrix = ∑ i, (σ i).matrix) : f ρ = ∑ i, f (σ i) := by
  simpa only [tsum_fintype] using h.distribute ρ σ (hasSum_fintype _).summable (by rwa [tsum_fintype])

theorem Weight.project [DecidableEq A] (h : Weight A f) (G : Set A) (ρ : SubState A) :
    f ρ ^ (2⁻¹ : ℝ) ≤ f (retain G ρ) ^ (2⁻¹ : ℝ) + f (retain Gᶜ ρ) ^ (2⁻¹ : ℝ) := by
  induction h with
  | leaf K =>
    have h := MatrixMap.ofReal_trace_conj_add_rpow_le ρ.posSemidef (K * setProj G) (K * setProj Gᶜ)
    rw [← Matrix.mul_add, proj_sum, Matrix.mul_one] at h
    dsimp only [retain]
    rw [leafW_conj, leafW_conj]
    exact h
  | mul c _ ih =>
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 2⁻¹ by norm_num), ← mul_add]
    exact mul_le_mul_right ih _
  | sum _ ih => exact rpow_inv_two_tsum_le_of_le_add ih

/-- A continuation carries its own probability bound, needed for dropping
an arbitrary bad projection partway through a request, not just at a leaf. -/
structure Payoff (f : SubState A → ℝ≥0∞) : Prop where
  weight : Weight A f
  le : ∀ ρ, f ρ ≤ wt ρ

theorem Payoff.drop [DecidableEq A] (h : Payoff f) (G : Set A) (ρ : SubState A) :
    f ρ ^ (2⁻¹ : ℝ) ≤ f (retain G ρ) ^ (2⁻¹ : ℝ) + diagMass Gᶜ ρ.matrix ^ (2⁻¹ : ℝ) :=
  (h.weight.project G ρ).trans (add_le_add le_rfl (Compare.root_mono ((h.le _).trans_eq (wt_retain _ _))))

theorem Payoff.average [Fintype ι] [Nonempty ι] {k : ι → SubState A → ℝ≥0∞}
    (h : ∀ i, Payoff (k i)) : Payoff (fun ρ ↦ avg fun i ↦ k i ρ) :=
  ⟨Weight.average fun i ↦ (h i).weight, fun ρ ↦ avg_le fun i ↦ (h i).le ρ⟩

theorem Payoff.restrict [DecidableEq A] (h : Payoff f) (G : Set A) :
    Payoff (fun ρ ↦ f (retain G ρ)) :=
  ⟨h.weight.restrict G, fun ρ ↦ (h.le _).trans (retain_le G ρ)⟩

theorem Payoff.instrument (d : DSubInstrument J ι Y) (k : ∀ i, SubState (Y i) → ℝ≥0∞)
    (h : ∀ i, Payoff (k i)) : Payoff (fun ρ ↦ ∑' i, k i (d.post ρ i)) :=
  ⟨Weight.instrument d k fun i ↦ (h i).weight,
    fun ρ ↦ (tsum_le_tsum fun i ↦ (h i).le _).trans (sumPost d ρ)⟩

theorem Payoff.outcome [MeasurableSpace ι] (d : DSubInstrument J ι Y) {W : Set ι}
    (hW : MeasurableSet W) : Payoff (fun ρ ↦ d.outcomeMeasure ρ W) := by
  refine ⟨Weight.outcome d hW, fun ρ ↦ ?_⟩
  rw [DSubInstrument.outcomeMeasure_apply _ _ hW]
  refine (tsum_le_tsum fun i ↦ ?_).trans (sumPost d ρ)
  by_cases hi : i ∈ W
  · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]; exact le_rfl
  · simp [hi]

end leanSphincs.QuantumGame.StaticWave.Cut
