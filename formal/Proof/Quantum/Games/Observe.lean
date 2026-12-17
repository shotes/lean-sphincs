module

public import Proof.Quantum.Games.Compare
public import Proof.Quantum.Games.Verifier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace leanSphincs.QuantumGame

open _root_.Quantum _root_.Quantum.Xmss.Hybrid MeasureTheory
open scoped ENNReal

variable {I Θ : Type} [Fintype Θ] [Nonempty Θ] {R : I → QReg}

theorem avg_flag_union {P Q : Θ → Prop} :
    avg (fun t ↦ flag (P t ∨ Q t)) ≤ avg (fun t ↦ flag (P t)) + avg (fun t ↦ flag (Q t)) := by
  rw [← avg_add]
  refine avg_mono fun t ↦ ?_
  by_cases h : P t
  · simp [h]
  · simp [h]

theorem avg_flag_list {T : Type} (L : List T) (P : T → Θ → Prop) {δ : ℝ≥0∞}
    (hp : ∀ x, avg (fun t ↦ flag (P x t)) ≤ δ) :
    avg (fun t ↦ flag (∃ x ∈ L, P x t)) ≤ L.length * δ := by
  induction L with
  | nil => simp [avg_const]
  | cons x xs ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm]
    exact avg_flag_union.trans (add_le_add (hp x) ih)

/-- Covers any signature bytes, including early rejections, without a distributional hypothesis
on the forgery. `π` is the reference permutation that determined its execution path. -/
theorem avg_changed_verifier (π : Equiv.Perm Model.KeccakState)
    (τ : Θ → Equiv.Perm Model.KeccakState) {δ : ℝ≥0∞}
    (hc : ∀ t, avg (fun θ ↦ flag (basisAnswer π t ≠ basisAnswer (τ θ) t)) ≤ δ)
    (pk : PK) (f : F) :
    avg (fun θ ↦ flag ((Spec.Gen.verify (Spec.hashesOf π) pk f.1.toList f.2).run ≠
      (Spec.Gen.verify (Spec.hashesOf (τ θ)) pk f.1.toList f.2).run)) ≤ 920 * δ := by
  obtain ⟨L, hL, h⟩ := verifier_footprint π pk f
  refine le_trans ?_ ((avg_flag_list L _ hc).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hL : (L.length : ℝ≥0∞) ≤ 920) zero_le))
  refine avg_mono fun θ ↦ flag_mono fun hn ↦ ?_
  by_contra! e
  exact hn (h (τ θ) e)

namespace Compare

private theorem law_le (A : Action R) (h : Honest) (a : Adversary R) :
    law A h a Set.univ ≤ 1 := by
  let : MeasurableSpace Output := ⊤
  have i : IsSubprobabilityMeasure (law A h a) := by unfold law lawOf; infer_instance
  exact i.1

theorem win_le_one (A : Action R) (h : Honest) (a : Adversary R) : win A h a ≤ 1 := by
  let : MeasurableSpace Output := ⊤
  exact (measure_mono (Set.subset_univ _)).trans (law_le A h a)

/-- Average against the full, possibly subnormalized, *reference* output law. -/
theorem avg_event (A : Action R) (h : Honest) (g : Θ → Honest) (a : Adversary R) {δ : ℝ≥0∞}
    (hv : ∀ f, avg (fun t ↦ flag (h.verify f ≠ (g t).verify f)) ≤ δ) :
    avg (fun t ↦ event A h a (g t)) ≤ win A h a + δ := by
  let : MeasurableSpace Output := ⊤
  let μ : Measure Output := law A h a
  let bad (t : Θ) := {o : Output | h.verify o.1 ≠ (g t).verify o.1}
  have hb : avg (fun t ↦ μ (bad t)) ≤ δ := by
    have hb' (t : Θ) : μ (bad t) = ∫⁻ o, flag (h.verify o.1 ≠ (g t).verify o.1) ∂μ := by
      rw [← lintegral_indicator_one (show MeasurableSet (bad t) from trivial)]
      apply lintegral_congr
      intro o
      by_cases e : h.verify o.1 = (g t).verify o.1 <;> simp [bad, e]
    simp only [hb', avg]
    have hm (f : Output → ℝ≥0∞) : Measurable f := fun _ _ ↦ trivial
    rw [← lintegral_finsetSum _ (f := fun t (o : Output) ↦
          flag (h.verify o.1 ≠ (g t).verify o.1)) (fun _ _ ↦ hm _),
      ← lintegral_const_mul _ (hm _)]
    refine le_trans (lintegral_mono (μ := μ) (g := fun _ ↦ δ) ?_) ?_
    · exact fun o ↦ hv o.1
    rw [lintegral_const]
    exact mul_le_of_le_one_right zero_le (law_le A h a)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← avg_const (T := Θ) (win A h a), ← avg_add]
  refine avg_mono fun t ↦ le_trans (measure_mono ?_) (measure_union_le {o | wins h o} (bad t))
  intro o ho
  by_cases e : h.verify o.1 = (g t).verify o.1
  · exact Or.inl ⟨e.trans ho.1, ho.2⟩
  · exact Or.inr e

/-- Uniform averaging of a pair of square-root error terms, including a classical term. -/
theorem avg_three (f g u v : Θ → ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ g t ^ (2⁻¹ : ℝ) + u t ^ (2⁻¹ : ℝ) + v t ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + avg u ^ (2⁻¹ : ℝ) + avg v ^ (2⁻¹ : ℝ) := by
  change uavg f ^ (2⁻¹ : ℝ) ≤ uavg g ^ (2⁻¹ : ℝ) + uavg u ^ (2⁻¹ : ℝ) + uavg v ^ (2⁻¹ : ℝ)
  simp only [uavg_sqrt_eq, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine le_trans ?_ ((l2_add_le (fun t ↦ g t ^ (2⁻¹ : ℝ) + u t ^ (2⁻¹ : ℝ))
    (fun t ↦ v t ^ (2⁻¹ : ℝ))).trans (add_le_add (l2_add_le _ _) le_rfl))
  unfold l2
  gcongr with t
  exact h t

theorem avg_two (f g u : Θ → ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ g t ^ (2⁻¹ : ℝ) + u t ^ (2⁻¹ : ℝ)) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + avg u ^ (2⁻¹ : ℝ) := by
  have hz : (0 : ℝ≥0∞) ^ (2⁻¹ : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
  have a := avg_three f g u (fun _ ↦ 0) (fun t ↦ by rw [hz, add_zero]; exact h t)
  rwa [avg_const (T := Θ) 0, hz, add_zero] at a

theorem avg_shift (f g : Θ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ t, f t ^ (2⁻¹ : ℝ) ≤ g t ^ (2⁻¹ : ℝ) + c) :
    avg f ^ (2⁻¹ : ℝ) ≤ avg g ^ (2⁻¹ : ℝ) + c := by
  have e : (c ^ 2) ^ (2⁻¹ : ℝ) = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have a := avg_two f g (fun _ ↦ c ^ 2) (fun t ↦ by rw [e]; exact h t)
  rwa [avg_const (T := Θ) (c ^ 2), e] at a

end Compare
end leanSphincs.QuantumGame
