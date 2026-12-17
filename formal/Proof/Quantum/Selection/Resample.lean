module

public import Proof.Quantum.Sampling.Function

@[expose] public section

/-!
# Trials at cells that the rest of the table does not see

For a uniform table `H : α → β`, let a set of trial cells `T H` lie in a set `E` of cells, have `L`
elements, and depend on `H` only off `E` (the trials of a key are chosen by what the key signs, which
the honest computation derives without reading `E`). Then `H` sends every trial into `R` with
probability exactly `(|R| / |β|)^L`, as if the trials were fixed (`prob_resample`).

The proof swaps the `E`-parts of two independent tables (`swapE`, an involution of
`(α → β) × (α → β)`): the trials of `H` read only the other table after the swap, which is then a fixed
set of `L` cells of a uniform table (`Sampling.card_agreesFun_allIn`).
-/

open Finset ENNReal

namespace leanSphincs.Quantum.Selection

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `H` off `E`, `G` on `E`. -/
def mixE (E : Finset α) (H G : α → β) : α → β := fun z => if z ∈ E then G z else H z

/-- Swap the `E`-parts of two tables. -/
def swapE (E : Finset α) : (α → β) × (α → β) ≃ (α → β) × (α → β) where
  toFun p := (mixE E p.1 p.2, mixE E p.2 p.1)
  invFun p := (mixE E p.1 p.2, mixE E p.2 p.1)
  left_inv p := by
    ext z <;> by_cases hz : z ∈ E <;> simp [mixE, hz]
  right_inv p := by
    ext z <;> by_cases hz : z ∈ E <;> simp [mixE, hz]

theorem card_forall_mem [Nonempty β] (X : Finset α) (R : Finset β) :
    #{G : α → β | ∀ z ∈ X, G z ∈ R} = #R ^ #X * Fintype.card β ^ (Fintype.card α - #X) := by
  have h := Sampling.card_agreesFun_allIn (∅ : Finset α) (fun _ => Classical.arbitrary β)
    X R (disjoint_empty_right X)
  simp only [Sampling.AgreesFun, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    card_empty, Nat.sub_zero] at h
  exact h

/-- **Resampling count.** Trials in `E`, chosen off `E`, `L` of them:
`#{H | every trial in R} = |R|^L · |β|^(|α| − L)`. -/
theorem card_resample [Nonempty β] (E : Finset α) (T : (α → β) → Finset α) (L : ℕ)
    (hTE : ∀ H, T H ⊆ E) (hT : ∀ H H', (∀ z ∉ E, H z = H' z) → T H = T H')
    (hcard : ∀ H, #(T H) = L) (R : Finset β) :
    #{H : α → β | ∀ z ∈ T H, H z ∈ R} = #R ^ L * Fintype.card β ^ (Fintype.card α - L) := by
  classical
  set bad : (α → β) → Prop := fun H => ∀ z ∈ T H, H z ∈ R with hbad
  have hmix : ∀ H G, bad (mixE E H G) ↔ ∀ z ∈ T H, G z ∈ R := by
    intro H G
    have hTm : T (mixE E H G) = T H := hT _ _ fun z hz => by simp [mixE, hz]
    simp only [hbad, hTm]
    refine forall₂_congr fun z hz => ?_
    simp [mixE, hTE H hz]
  have hprod : #{p : (α → β) × (α → β) | bad p.1} = #{H : α → β | bad H} * Fintype.card (α → β) := by
    rw [show ({p : (α → β) × (α → β) | bad p.1} : Finset _) =
        ({H : α → β | bad H} : Finset (α → β)) ×ˢ (univ : Finset (α → β)) by
      ext p; simp, card_product, card_univ]
  have hswap : #{p : (α → β) × (α → β) | bad p.1} = #{p : (α → β) × (α → β) | bad (swapE E p).1} := by
    simp only [card_filter]
    exact (Fintype.sum_equiv (swapE E) _ _ fun p => rfl).symm
  have hsplit : #{p : (α → β) × (α → β) | bad (swapE E p).1} =
      Fintype.card (α → β) * (#R ^ L * Fintype.card β ^ (Fintype.card α - L)) := by
    simp only [card_filter, Fintype.sum_prod_type]
    rw [← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun H _ => ?_
    have : ∀ G, (bad (swapE E (H, G)).1) ↔ ∀ z ∈ T H, G z ∈ R := fun G => hmix H G
    simp only [this, ← card_filter]
    rw [card_forall_mem, hcard]
  have hpos : 0 < Fintype.card (α → β) := Fintype.card_pos
  rw [hswap, hsplit, Nat.mul_comm] at hprod
  exact (Nat.eq_of_mul_eq_mul_right hpos hprod).symm

variable [SampleableType (α → β)]

/-- **Resampling law.** Trials in `E`, chosen off `E`, `L` of them: a uniform table sends them all
into `R` with probability exactly `(|R| / |β|)^L`. -/
theorem prob_resample [Nonempty β] (E : Finset α) (T : (α → β) → Finset α) (L : ℕ)
    (hTE : ∀ H, T H ⊆ E) (hT : ∀ H H', (∀ z ∉ E, H z = H' z) → T H = T H')
    (hcard : ∀ H, #(T H) = L) (R : Finset β) :
    Pr{let H ← $ᵗ (α → β)}[∀ z ∈ T H, H z ∈ R] = ((#R : ℝ≥0∞) / Fintype.card β) ^ L := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_resample E T L hTE hT hcard R, Fintype.card_fun]
  have hL : L ≤ Fintype.card α := by
    rw [← hcard (Classical.arbitrary _)]
    exact card_le_univ _
  have hβ : (Fintype.card β : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hβ' : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hL
  rw [hr, Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add, ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ hβ) (ENNReal.pow_ne_top hβ'),
    div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-! ### Union bounds for uniform samples -/

section Uniform

variable {Ω : Type} [Fintype Ω] [SampleableType Ω]

theorem prob_mono_uniform {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) :
    Pr{let ω ← $ᵗ Ω}[p ω] ≤ Pr{let ω ← $ᵗ Ω}[q ω] := by
  classical
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, h ω (mem_filter.1 hω).2⟩

/-- The union bound. -/
theorem prob_exists_le_sum {ι : Type} (I : Finset ι) (p : ι → Ω → Prop) :
    Pr{let ω ← $ᵗ Ω}[∃ i ∈ I, p i ω] ≤ ∑ i ∈ I, Pr{let ω ← $ᵗ Ω}[p i ω] := by
  classical
  have hsub : (univ.filter fun ω => ∃ i ∈ I, p i ω) ⊆ I.biUnion fun i => univ.filter (p i) := by
    intro ω hω
    obtain ⟨i, hi, hp⟩ := (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  rw [SampleableType.prEvent_uniformSample]
  simp only [SampleableType.prEvent_uniformSample]
  rw [div_eq_mul_inv]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  gcongr
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

/-- Pairwise exclusive events have total probability at most one. -/
theorem sum_prob_le_one {ι : Type} [DecidableEq ι] [Nonempty Ω] (I : Finset ι) (p : ι → Ω → Prop)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ ω, p i ω → ¬p j ω) :
    ∑ i ∈ I, Pr{let ω ← $ᵗ Ω}[p i ω] ≤ 1 := by
  classical
  simp only [SampleableType.prEvent_uniformSample, div_eq_mul_inv]
  rw [← sum_mul]
  have hdisj : (I : Set ι).PairwiseDisjoint fun i => univ.filter (p i) := by
    intro i hi j hj hij
    exact disjoint_left.2 fun ω hωi hωj =>
      h i hi j hj hij ω (mem_filter.1 hωi).2 (mem_filter.1 hωj).2
  have hcard : ∑ i ∈ I, #(univ.filter (p i)) ≤ Fintype.card Ω := by
    rw [← card_biUnion hdisj, ← card_univ]
    exact card_le_card (subset_univ _)
  have hN : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc (∑ i ∈ I, (#(univ.filter (p i)) : ℝ≥0∞)) * (Fintype.card Ω : ℝ≥0∞)⁻¹
      ≤ (Fintype.card Ω : ℝ≥0∞) * (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast hcard
    _ = 1 := ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _)

end Uniform

end leanSphincs.Quantum.Selection
