module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-! # Trials of a uniform random function

The random-function counterpart of `Proof.Quantum.Sampling.Permutation`. For a uniformly random
`f : α → β` the values at distinct inputs are independent and uniform: `prob_allIn_fun` gives

    Pr[f x ∈ B for every trial x] = (|B| / |β|)^L

exactly. After a prior exposure, a table `t` on `D` (any values; no injectivity is needed) and
trials outside `D`, `prob_agreesFun_allIn` gives the same factor as a conditional probability:

    Pr[f agrees with t on D ∧ all trials land in B] = (|B| / |β|)^L · Pr[f agrees with t on D].

The proofs count functions: such a function is a point of a product of finite sets. -/

open Finset
open scoped ENNReal

namespace leanSphincs.Quantum.Sampling

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The function `f` agrees with the exposed table `t` on the domain `D`. -/
def AgreesFun (D : Finset α) (t : α → β) (f : α → β) : Prop :=
  ∀ u ∈ D, f u = t u

instance (D : Finset α) (t : α → β) : DecidablePred (AgreesFun D t) :=
  fun f ↦ inferInstanceAs (Decidable (∀ u ∈ D, f u = t u))

/-- Counting functions that agree with `t` on `D` and send every trial `x ∈ X` (with `X` disjoint
from `D`) into `B`: `|B|^|X| · |β|^(|α| − |D| − |X|)`. -/
theorem card_agreesFun_allIn (D : Finset α) (t : α → β) (X : Finset α) (B : Finset β)
    (hXD : Disjoint X D) :
    #{f | AgreesFun D t f ∧ ∀ x ∈ X, f x ∈ B} =
      #B ^ #X * Fintype.card β ^ (Fintype.card α - #D - #X) := by
  let S : ∀ _ : α, Finset β := fun a ↦ if a ∈ D then {t a} else if a ∈ X then B else univ
  have hset : ({f | AgreesFun D t f ∧ ∀ x ∈ X, f x ∈ B} : Finset (α → β)) =
      Fintype.piFinset S := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    simp only [AgreesFun, S]
    constructor
    · rintro ⟨hD, hX⟩ a
      by_cases ha : a ∈ D
      · simp [ha, hD a ha]
      · by_cases hx : a ∈ X
        · simp [ha, hx, hX a hx]
        · simp [ha, hx]
    · intro h
      refine ⟨fun u hu ↦ ?_, fun x hx ↦ ?_⟩
      · simpa [hu] using h u
      · have hxD : x ∉ D := disjoint_left.1 hXD hx
        simpa [hxD, hx] using h x
  rw [hset, Fintype.card_piFinset]
  simp only [S, apply_ite card, card_singleton]
  rw [prod_ite, prod_const_one, one_mul, prod_ite, prod_const, prod_const, filter_filter,
    filter_filter]
  have h1 : ({a | a ∉ D ∧ a ∈ X} : Finset α) = X := by
    ext a
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hx ↦ disjoint_left.1 hXD hx
  have h2 : ({a | a ∉ D ∧ a ∉ X} : Finset α) = (X ∪ D)ᶜ := by
    ext a
    simp [and_comm]
  rw [h1, h2, card_compl, card_union_of_disjoint hXD, card_univ]
  congr 2
  omega

/-- The trials and the exposed domain fit into `α`. -/
theorem card_add_card_le_fun (D X : Finset α) (hXD : Disjoint X D) :
    #X + #D ≤ Fintype.card α := by
  rw [← card_union_of_disjoint hXD]
  exact card_le_univ _

variable [SampleableType (α → β)]

/-- A uniform function agrees with a table on `D` with probability `|β|^(|α| − |D|) / |β|^|α|`. -/
theorem prob_agreesFun (D : Finset α) (t : α → β) :
    Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f] =
      ((Fintype.card β ^ (Fintype.card α - #D) : ℕ) : ℝ≥0∞) /
        (Fintype.card β ^ Fintype.card α : ℕ) := by
  have h := card_agreesFun_allIn D t ∅ univ (disjoint_empty_left D)
  simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, card_empty, pow_zero,
    one_mul, Nat.sub_zero] at h
  rw [SampleableType.prEvent_uniformSample, h, Fintype.card_fun]

/-- **Random function after an exposure (exact law).** For a uniform `f : α → β`, a table `t` on
`D` and trials `X` disjoint from `D`: the probability that `f` agrees with `t` and sends every
trial into `B` is `(|B| / |β|)^|X|` times the probability of agreeing. -/
theorem prob_agreesFun_allIn (D : Finset α) (t : α → β) (X : Finset α) (B : Finset β)
    (hXD : Disjoint X D) :
    Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f ∧ ∀ x ∈ X, f x ∈ B] =
      ((#B : ℝ≥0∞) / Fintype.card β) ^ #X * Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f] := by
  rw [prob_agreesFun, SampleableType.prEvent_uniformSample, card_agreesFun_allIn D t X B hXD,
    Fintype.card_fun]
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hβ : (Fintype.card β : ℝ≥0∞) ≠ 0 := by
    have : Nonempty β := ⟨(Classical.arbitrary (α → β)) x⟩
    exact_mod_cast Fintype.card_ne_zero
  have hβ' : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hL : #X ≤ Fintype.card α - #D := by have := card_add_card_le_fun D X hXD; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hL
  rw [hr, Nat.add_sub_cancel_left]
  simp only [div_eq_mul_inv]
  push_cast
  calc (#B : ℝ≥0∞) ^ #X * (Fintype.card β : ℝ≥0∞) ^ r *
        ((Fintype.card β : ℝ≥0∞) ^ Fintype.card α)⁻¹
      = (#B : ℝ≥0∞) ^ #X * (Fintype.card β : ℝ≥0∞) ^ r *
          ((Fintype.card β : ℝ≥0∞) ^ Fintype.card α)⁻¹ *
          ((Fintype.card β : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞)⁻¹) ^ #X := by
        rw [ENNReal.mul_inv_cancel hβ hβ', one_pow, mul_one]
    _ = _ := by ring

/-- **Random function (exact law).** A uniform function sends all the distinct trials `X` into `B`
with probability `(|B| / |β|)^|X|`. -/
theorem prob_allIn_fun (X : Finset α) (B : Finset β) :
    Pr{let f ← $ᵗ (α → β)}[∀ x ∈ X, f x ∈ B] = ((#B : ℝ≥0∞) / Fintype.card β) ^ #X := by
  have h := prob_agreesFun_allIn (∅ : Finset α) (Classical.arbitrary (α → β)) X B
    (disjoint_empty_right X)
  have h1 : Pr{let f ← $ᵗ (α → β)}[AgreesFun (∅ : Finset α) (Classical.arbitrary (α → β)) f] = 1 :=
    (SampleableType.prEvent_uniformSample_eq_one_iff _).2 fun f u hu ↦ absurd hu (notMem_empty u)
  rw [h1, mul_one] at h
  simpa only [AgreesFun, notMem_empty, IsEmpty.forall_iff, implies_true, true_and] using h

/-- Distinct indexed trials: `Pr[∀ i, f (x i) ∈ B] = (|B| / |β|)^|ι|`. -/
theorem prob_forall_fun {ι : Type} [Fintype ι] (x : ι → α) (hx : Function.Injective x)
    (B : Finset β) :
    Pr{let f ← $ᵗ (α → β)}[∀ i, f (x i) ∈ B] = ((#B : ℝ≥0∞) / Fintype.card β) ^ Fintype.card ι := by
  have h := prob_allIn_fun (univ.image x) B
  rw [card_image_of_injective _ hx, card_univ] at h
  simpa using h

/-- Distinct indexed trials outside an exposed table:
`Pr[agree ∧ ∀ i, f (x i) ∈ B] = (|B| / |β|)^|ι| · Pr[agree]`. -/
theorem prob_agreesFun_forall {ι : Type} [Fintype ι] (D : Finset α) (t : α → β) (x : ι → α)
    (hx : Function.Injective x) (hxD : ∀ i, x i ∉ D) (B : Finset β) :
    Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f ∧ ∀ i, f (x i) ∈ B] =
      ((#B : ℝ≥0∞) / Fintype.card β) ^ Fintype.card ι *
        Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f] := by
  have h := prob_agreesFun_allIn D t (univ.image x) B
    (disjoint_left.2 fun _ hy ↦ by obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact hxD i)
  rw [card_image_of_injective _ hx, card_univ] at h
  simpa using h

/-- Distinct listed trials outside an exposed table:
`Pr[agree ∧ ∀ x ∈ xs, f x ∈ B] = (|B| / |β|)^length · Pr[agree]`. -/
theorem prob_agreesFun_forall_mem_list (D : Finset α) (t : α → β) (xs : List α)
    (hxs : xs.Nodup) (hxD : ∀ x ∈ xs, x ∉ D) (B : Finset β) :
    Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f ∧ ∀ x ∈ xs, f x ∈ B] =
      ((#B : ℝ≥0∞) / Fintype.card β) ^ xs.length *
        Pr{let f ← $ᵗ (α → β)}[AgreesFun D t f] := by
  have h := prob_agreesFun_allIn D t xs.toFinset B
    (disjoint_left.2 fun x hx ↦ hxD x (List.mem_toFinset.1 hx))
  rw [List.toFinset_card_of_nodup hxs] at h
  simpa using h

/-- Distinct listed trials: `Pr[∀ x ∈ xs, f x ∈ B] = (|B| / |β|)^length`. -/
theorem prob_forall_mem_list_fun (xs : List α) (hxs : xs.Nodup) (B : Finset β) :
    Pr{let f ← $ᵗ (α → β)}[∀ x ∈ xs, f x ∈ B] = ((#B : ℝ≥0∞) / Fintype.card β) ^ xs.length := by
  have h := prob_allIn_fun xs.toFinset B
  rw [List.toFinset_card_of_nodup hxs] at h
  simpa using h

end leanSphincs.Quantum.Sampling
