module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-! # Sampling outputs of a uniform permutation without replacement

A uniformly random permutation `σ` of a finite type `α` with `N` elements, evaluated at `L`
distinct inputs, gives `L` outputs drawn **without replacement**. For a set `B` of `A` outputs,
`prob_allIn_perm` is the exact law

    Pr[σ x ∈ B for every trial x] = A.descFactorial L / N.descFactorial L
                                  = Π_{k<L} (A − k) / (N − k),

and `prob_allIn_perm_le` the bound `(A / N)^L`, from `(A − k)/(N − k) ≤ A/N` when `A ≤ N`.

The same holds after a prior exposure. A partial table `t` on a domain `D` (injective there) is the
part of `σ` already seen; trials outside `D` then land among the `N − |D|` unexposed outputs.
`prob_agrees_allIn_perm` states, as a conditional probability written without division,

    Pr[σ agrees with t on D ∧ all trials land in B]
      = (|B \ t(D)|.descFactorial L / (N − |D|).descFactorial L) · Pr[σ agrees with t on D],

and `prob_agrees_allIn_perm_le` bounds the factor by `(|B| / (N − |D|))^L`. Everything is stated for
the canonical sampler `$ᵗ Equiv.Perm α` under any `SampleableType` instance; the proofs are by
counting permutations, by induction over the trials (fixing one fresh output at a time). -/

open Finset
open scoped ENNReal Nat

namespace leanSphincs.Quantum.Sampling

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The permutation `σ` agrees with the exposed table `t` on the domain `D`. -/
def Agrees (D : Finset α) (t : α → α) (σ : Equiv.Perm α) : Prop :=
  ∀ u ∈ D, σ u = t u

instance (D : Finset α) (t : α → α) : DecidablePred (Agrees D t) :=
  fun σ ↦ inferInstanceAs (Decidable (∀ u ∈ D, σ u = t u))

/-! ## Counting -/

/-- Extending an injective table at a fresh input with a fresh output keeps it injective. -/
theorem injOn_update {D : Finset α} {t : α → α} (ht : Set.InjOn t D) {u v : α} (hu : u ∉ D)
    (hv : v ∉ D.image t) : Set.InjOn (Function.update t u v) (insert u D : Finset α) := by
  intro a ha b hb hab
  simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
  have hne : ∀ c ∈ D, c ≠ u := fun c hc h ↦ hu (h ▸ hc)
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · rw [Function.update_self, Function.update_of_ne (hne b hb)] at hab
    exact absurd (mem_image.2 ⟨b, hb, hab.symm⟩) hv
  · rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab
    exact absurd (mem_image.2 ⟨a, ha, hab⟩) hv
  · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab
    exact ht ha hb hab

/-- The range of the extended table. -/
theorem image_insert_update {D : Finset α} {t : α → α} {u : α} (hu : u ∉ D) (v : α) :
    (insert u D).image (Function.update t u v) = insert v (D.image t) := by
  rw [image_insert, Function.update_self]
  congr 1
  exact image_congr fun c hc ↦ Function.update_of_ne (fun (h : c = u) ↦ hu (h ▸ hc)) _ _

/-- Splitting by the value at a fresh input: the agreeing permutations whose value at `u ∉ D`
lies in `C` are those agreeing with an extension `t[u ↦ v]` for a fresh output `v ∈ C`. -/
theorem card_agrees_split (D : Finset α) (t : α → α) {u : α} (hu : u ∉ D) (C : Finset α)
    (P : Equiv.Perm α → Prop) [DecidablePred P] :
    #{σ | Agrees D t σ ∧ σ u ∈ C ∧ P σ} =
      ∑ v ∈ C \ D.image t, #{σ | Agrees (insert u D) (Function.update t u v) σ ∧ P σ} := by
  rw [card_eq_sum_card_fiberwise (f := fun σ ↦ σ u) (t := C \ D.image t)]
  · refine sum_congr rfl fun v hv ↦ congrArg card ?_
    ext σ
    simp only [mem_filter, mem_univ, true_and]
    simp only [Agrees, forall_mem_insert, Function.update_self]
    constructor
    · rintro ⟨⟨hD, -, hP⟩, rfl⟩
      exact ⟨⟨rfl, fun c hc ↦ by
        rw [Function.update_of_ne (fun (h : c = u) ↦ hu (h ▸ hc)), hD c hc]⟩, hP⟩
    · rintro ⟨⟨hvu, hD⟩, hP⟩
      refine ⟨⟨fun c hc ↦
        (hD c hc).trans (Function.update_of_ne (fun (h : c = u) ↦ hu (h ▸ hc)) _ _),
        hvu ▸ (mem_sdiff.1 hv).1, hP⟩, hvu⟩
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
    refine mem_sdiff.2 ⟨hσ.2.1, fun himg ↦ ?_⟩
    obtain ⟨c, hc, hcu⟩ := mem_image.1 himg
    exact hu (σ.injective ((hσ.1 c hc).trans hcu) ▸ hc)

/-- Exactly `(N − |D|)!` permutations agree with an injective table on `D`. -/
theorem card_agrees (D : Finset α) (t : α → α) (ht : Set.InjOn t D) :
    #{σ | Agrees D t σ} = (Fintype.card α - #D)! := by
  induction hn : Fintype.card α - #D generalizing D t with
  | zero =>
    have hD : D = univ := eq_univ_of_card D (le_antisymm (card_le_univ D) (by omega))
    subst hD
    have hinj : Function.Injective t := fun a b h ↦ ht (mem_coe.2 (mem_univ a))
      (mem_coe.2 (mem_univ b)) h
    let e := Equiv.ofBijective t hinj.bijective_of_finite
    rw [Nat.factorial_zero, card_eq_one]
    refine ⟨e, ?_⟩
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    simp only [Agrees, mem_univ, true_implies]
    exact ⟨fun h ↦ Equiv.ext fun a ↦ h a, fun h a ↦ by rw [h]; rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ : ∃ u, u ∉ D := by
      by_contra! h
      have : D = univ := eq_univ_of_forall h
      subst this
      simp at hn
    have hsplit := card_agrees_split D t hu univ (fun _ ↦ True)
    simp only [mem_univ, and_true] at hsplit
    rw [hsplit]
    have hcard : #(univ \ D.image t) = n + 1 := by
      rw [card_univ_sdiff, card_image_of_injOn ht, hn]
    rw [sum_const_nat (m := n !), hcard, Nat.factorial_succ]
    intro v hv
    exact ih _ _ (injOn_update ht hu (mem_sdiff.1 hv).2) (by rw [card_insert_of_notMem hu]; omega)

/-- Counting permutations that agree with an injective table on `D` and send every trial
`x ∈ X` (with `X` disjoint from `D`) into `B`. -/
theorem card_agrees_allIn (D : Finset α) (t : α → α) (ht : Set.InjOn t D) (X B : Finset α)
    (hXD : Disjoint X D) :
    #{σ | Agrees D t σ ∧ ∀ x ∈ X, σ x ∈ B} =
      (#(B \ D.image t)).descFactorial #X * (Fintype.card α - #D - #X)! := by
  induction X using Finset.induction_on generalizing D t with
  | empty =>
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true, card_empty,
      Nat.descFactorial_zero, one_mul, Nat.sub_zero]
    exact card_agrees D t ht
  | @insert x X hx ih =>
    have hxD : x ∉ D := disjoint_left.1 hXD (mem_insert_self x X)
    have hXD' : Disjoint X (insert x D) :=
      disjoint_insert_right.2 ⟨hx, disjoint_of_subset_left (subset_insert x X) hXD⟩
    have hset : #{σ | Agrees D t σ ∧ ∀ y ∈ insert x X, σ y ∈ B} =
        #{σ | Agrees D t σ ∧ σ x ∈ B ∧ ∀ y ∈ X, σ y ∈ B} := by
      congr 1
      ext σ
      simp only [mem_filter, mem_univ, true_and, forall_mem_insert]
    rw [hset, card_agrees_split D t hxD B (fun σ ↦ ∀ y ∈ X, σ y ∈ B)]
    have hterm : ∀ v ∈ B \ D.image t,
        #{σ | Agrees (insert x D) (Function.update t x v) σ ∧ ∀ y ∈ X, σ y ∈ B} =
          (#(B \ D.image t) - 1).descFactorial #X * (Fintype.card α - #D - (#X + 1))! := by
      intro v hv
      rw [ih _ _ (injOn_update ht hxD (mem_sdiff.1 hv).2) hXD', image_insert_update hxD,
        sdiff_insert, card_erase_of_mem hv, card_insert_of_notMem hxD]
      congr 2
      omega
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, card_insert_of_notMem hx, ← mul_assoc]
    congr 1
    rcases Nat.eq_zero_or_pos #(B \ D.image t) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [hk, Nat.succ_descFactorial_succ]
      simp

/-- The trials and the exposed domain fit into `α`. -/
theorem card_add_card_le (D X : Finset α) (hXD : Disjoint X D) :
    #X + #D ≤ Fintype.card α := by
  rw [← card_union_of_disjoint hXD]
  exact card_le_univ _

/-- The fresh landing outputs are among the unexposed ones. -/
theorem card_sdiff_image_le (D : Finset α) (t : α → α) (ht : Set.InjOn t D) (B : Finset α) :
    #(B \ D.image t) ≤ Fintype.card α - #D := by
  have := card_le_univ (B \ D.image t ∪ D.image t)
  rw [card_union_of_disjoint sdiff_disjoint, card_image_of_injOn ht] at this
  omega

/-! ## The product of without-replacement ratios is at most the power -/

/-- Cross-multiplied, `Π_{k<L} (a − k)/(n − k) ≤ (a / n)^L` for `a ≤ n`. -/
theorem descFactorial_mul_pow_le {a n : ℕ} (han : a ≤ n) (L : ℕ) :
    a.descFactorial L * n ^ L ≤ a ^ L * n.descFactorial L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hstep : (a - L) * n ≤ a * (n - L) := by
      rw [Nat.sub_mul, Nat.mul_sub]
      exact Nat.sub_le_sub_left (by rw [Nat.mul_comm L n]; exact Nat.mul_le_mul_right L han) _
    calc a.descFactorial (L + 1) * n ^ (L + 1)
        = (a.descFactorial L * n ^ L) * ((a - L) * n) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring
      _ ≤ (a ^ L * n.descFactorial L) * (a * (n - L)) := Nat.mul_le_mul ih hstep
      _ = a ^ (L + 1) * n.descFactorial (L + 1) := by
          rw [Nat.descFactorial_succ, pow_succ]; ring

/-- The ratio of falling factorials is the product of the without-replacement ratios
`Π_{k<L} (a − k)/(n − k)`. -/
theorem descFactorial_div_eq_prod (a n L : ℕ) :
    (a.descFactorial L : ℝ≥0∞) / n.descFactorial L =
      ∏ k ∈ range L, ((a - k : ℕ) : ℝ≥0∞) / (n - k : ℕ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, div_eq_mul_inv,
    ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _),
    ← prod_mul_distrib]
  simp only [div_eq_mul_inv]

/-- `a.descFactorial L / n.descFactorial L ≤ (a / n)^L` for `a ≤ n`, in `ℝ≥0∞`. -/
theorem descFactorial_div_le_pow {a n : ℕ} (han : a ≤ n) (L : ℕ) :
    (a.descFactorial L : ℝ≥0∞) / n.descFactorial L ≤ ((a : ℝ≥0∞) / n) ^ L := by
  rcases Nat.eq_zero_or_pos (a.descFactorial L) with h0 | hpos
  · simp [h0]
  have hLa : L ≤ a := by
    by_contra h
    exact hpos.ne' (Nat.descFactorial_eq_zero_iff_lt.2 (by omega))
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · simp
  have hn : n ≠ 0 := by omega
  have hnL : ((n : ℝ≥0∞) ^ L) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn)
  have hnL' : ((n : ℝ≥0∞) ^ L) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  have hd : (n.descFactorial L : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (hLa.trans han)).ne'
  rw [div_eq_mul_inv (a : ℝ≥0∞), mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hnL) (Or.inl hnL'), mul_comm, ← mul_div_assoc,
    ENNReal.div_le_iff hd (ENNReal.natCast_ne_top _), mul_comm]
  exact_mod_cast descFactorial_mul_pow_le han L

/-! ## Probabilities -/

/-- `x · (n − L)! / n! = x / n.descFactorial L` for `L ≤ n`. -/
theorem mul_factorial_div_factorial (x : ℕ) {n L : ℕ} (hL : L ≤ n) :
    ((x * (n - L)! : ℕ) : ℝ≥0∞) / (n ! : ℕ) = (x : ℝ≥0∞) / n.descFactorial L := by
  rw [← Nat.factorial_mul_descFactorial hL, Nat.cast_mul, Nat.cast_mul, mul_comm ((n - L)! : ℝ≥0∞),
    ENNReal.mul_div_mul_right _ _ (by exact_mod_cast (n - L).factorial_ne_zero)
      (ENNReal.natCast_ne_top _)]

variable [SampleableType (Equiv.Perm α)]

/-- A uniform permutation agrees with an injective table on `D` with probability
`(N − |D|)! / N!`. -/
theorem prob_agrees_perm (D : Finset α) (t : α → α) (ht : Set.InjOn t D) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] =
      ((Fintype.card α - #D)! : ℝ≥0∞) / (Fintype.card α)! := by
  rw [SampleableType.prEvent_uniformSample, card_agrees D t ht, Fintype.card_perm]

/-- **Without replacement after an exposure (exact law).** For a uniform permutation, an
injective exposed table `t` on `D` and trials `X` disjoint from `D`: the probability that `σ`
agrees with `t` and sends every trial into `B` is the probability of agreeing times
`|B \ t(D)|.descFactorial |X| / (N − |D|).descFactorial |X|`. -/
theorem prob_agrees_allIn_perm (D : Finset α) (t : α → α) (ht : Set.InjOn t D) (X B : Finset α)
    (hXD : Disjoint X D) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∀ x ∈ X, σ x ∈ B] =
      ((#(B \ D.image t)).descFactorial #X : ℝ≥0∞) / (Fintype.card α - #D).descFactorial #X *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  have hL : #X ≤ Fintype.card α - #D := by have := card_add_card_le D X hXD; omega
  rw [prob_agrees_perm D t ht, SampleableType.prEvent_uniformSample,
    card_agrees_allIn D t ht X B hXD,
    Fintype.card_perm, Nat.sub_sub, ← Nat.sub_sub,
    ← mul_factorial_div_factorial _ hL]
  have hf : ((Fintype.card α - #D)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf' : ((Fintype.card α - #D)! : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [div_eq_mul_inv]
  calc (((#(B \ D.image t)).descFactorial #X * (Fintype.card α - #D - #X)! : ℕ) : ℝ≥0∞) *
        ((Fintype.card α)! : ℝ≥0∞)⁻¹
      = (((#(B \ D.image t)).descFactorial #X * (Fintype.card α - #D - #X)! : ℕ) : ℝ≥0∞) *
        ((Fintype.card α)! : ℝ≥0∞)⁻¹ *
          (((Fintype.card α - #D)! : ℝ≥0∞) * ((Fintype.card α - #D)! : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hf hf', mul_one]
    _ = _ := by push_cast; ring

/-- **Without replacement after an exposure (bound).** The factor of `prob_agrees_allIn_perm` is
at most `(|B \ t(D)| / (N − |D|))^|X|`. -/
theorem prob_agrees_allIn_perm_le_sdiff (D : Finset α) (t : α → α) (ht : Set.InjOn t D)
    (X B : Finset α) (hXD : Disjoint X D) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∀ x ∈ X, σ x ∈ B] ≤
      ((#(B \ D.image t) : ℝ≥0∞) / (Fintype.card α - #D : ℕ)) ^ #X *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  rw [prob_agrees_allIn_perm D t ht X B hXD]
  gcongr
  exact descFactorial_div_le_pow (card_sdiff_image_le D t ht B) _

/-- **Without replacement after an exposure (bound by the full landing set).**
`Pr[agree ∧ all trials in B] ≤ (|B| / (N − |D|))^|X| · Pr[agree]`. -/
theorem prob_agrees_allIn_perm_le (D : Finset α) (t : α → α) (ht : Set.InjOn t D)
    (X B : Finset α) (hXD : Disjoint X D) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∀ x ∈ X, σ x ∈ B] ≤
      ((#B : ℝ≥0∞) / (Fintype.card α - #D : ℕ)) ^ #X *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  refine (prob_agrees_allIn_perm_le_sdiff D t ht X B hXD).trans ?_
  gcongr
  exact sdiff_subset

/-- **Without replacement (exact law).** A uniform permutation sends all the distinct trials `X`
into `B` with probability `|B|.descFactorial |X| / N.descFactorial |X|`. -/
theorem prob_allIn_perm (X B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ X, σ x ∈ B] =
      ((#B).descFactorial #X : ℝ≥0∞) / (Fintype.card α).descFactorial #X := by
  have h := prob_agrees_allIn_perm (∅ : Finset α) id (by simp) X B (disjoint_empty_right X)
  have h1 : Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees (∅ : Finset α) id σ] = 1 :=
    (SampleableType.prEvent_uniformSample_eq_one_iff _).2 fun σ u hu ↦ absurd hu (notMem_empty u)
  rw [h1, mul_one] at h
  simpa only [Agrees, notMem_empty, IsEmpty.forall_iff, implies_true, true_and, image_empty,
    sdiff_empty, card_empty, Nat.sub_zero] using h

/-- **Without replacement (exact law, product form).**
`Pr[all distinct trials land in B] = Π_{k<|X|} (|B| − k)/(N − k)`. -/
theorem prob_allIn_perm_eq_prod (X B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ X, σ x ∈ B] =
      ∏ k ∈ range #X, ((#B - k : ℕ) : ℝ≥0∞) / (Fintype.card α - k : ℕ) := by
  rw [prob_allIn_perm, descFactorial_div_eq_prod]

/-- **Without replacement (bound).** `Pr[all distinct trials land in B] ≤ (|B| / N)^|X|`. -/
theorem prob_allIn_perm_le (X B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ X, σ x ∈ B] ≤
      ((#B : ℝ≥0∞) / Fintype.card α) ^ #X := by
  rw [prob_allIn_perm]
  exact descFactorial_div_le_pow (card_le_univ B) _

/-! ## Indexed and list forms of the trials -/

/-- Distinct indexed trials: `Pr[∀ i, σ (x i) ∈ B] ≤ (|B| / N)^|ι|`. -/
theorem prob_forall_perm_le {ι : Type} [Fintype ι] (x : ι → α) (hx : Function.Injective x)
    (B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ i, σ (x i) ∈ B] ≤
      ((#B : ℝ≥0∞) / Fintype.card α) ^ Fintype.card ι := by
  have h := prob_allIn_perm_le (univ.image x) B
  rw [card_image_of_injective _ hx, card_univ] at h
  simpa using h

/-- Distinct indexed trials outside an injective exposed table:
`Pr[agree ∧ ∀ i, σ (x i) ∈ B] ≤ (|B| / (N − |D|))^|ι| · Pr[agree]`. -/
theorem prob_agrees_forall_perm_le (D : Finset α) (t : α → α) (ht : Set.InjOn t D)
    {ι : Type} [Fintype ι] (x : ι → α) (hx : Function.Injective x) (hxD : ∀ i, x i ∉ D)
    (B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∀ i, σ (x i) ∈ B] ≤
      ((#B : ℝ≥0∞) / (Fintype.card α - #D : ℕ)) ^ Fintype.card ι *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  have h := prob_agrees_allIn_perm_le D t ht (univ.image x) B
    (disjoint_left.2 fun _ hy ↦ by obtain ⟨i, -, rfl⟩ := mem_image.1 hy; exact hxD i)
  rw [card_image_of_injective _ hx, card_univ] at h
  simpa using h

/-- Distinct listed trials: `Pr[∀ x ∈ xs, σ x ∈ B] ≤ (|B| / N)^length`. -/
theorem prob_forall_mem_list_perm_le (xs : List α) (hxs : xs.Nodup) (B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ xs, σ x ∈ B] ≤
      ((#B : ℝ≥0∞) / Fintype.card α) ^ xs.length := by
  have h := prob_allIn_perm_le xs.toFinset B
  rw [List.toFinset_card_of_nodup hxs] at h
  simpa using h

/-- Distinct listed trials outside an injective exposed table:
`Pr[agree ∧ ∀ x ∈ xs, σ x ∈ B] ≤ (|B| / (N − |D|))^length · Pr[agree]`. -/
theorem prob_agrees_forall_mem_list_perm_le (D : Finset α) (t : α → α) (ht : Set.InjOn t D)
    (xs : List α) (hxs : xs.Nodup) (hxD : ∀ x ∈ xs, x ∉ D) (B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ ∧ ∀ x ∈ xs, σ x ∈ B] ≤
      ((#B : ℝ≥0∞) / (Fintype.card α - #D : ℕ)) ^ xs.length *
        Pr{let σ ← $ᵗ Equiv.Perm α}[Agrees D t σ] := by
  have h := prob_agrees_allIn_perm_le D t ht xs.toFinset B
    (disjoint_left.2 fun x hx ↦ hxD x (List.mem_toFinset.1 hx))
  rw [List.toFinset_card_of_nodup hxs] at h
  simpa using h

/-- Distinct listed trials, exact law:
`Pr[∀ x ∈ xs, σ x ∈ B] = |B|.descFactorial L / N.descFactorial L`. -/
theorem prob_forall_mem_list_perm (xs : List α) (hxs : xs.Nodup) (B : Finset α) :
    Pr{let σ ← $ᵗ Equiv.Perm α}[∀ x ∈ xs, σ x ∈ B] =
      ((#B).descFactorial xs.length : ℝ≥0∞) / (Fintype.card α).descFactorial xs.length := by
  have h := prob_allIn_perm xs.toFinset B
  rw [List.toFinset_card_of_nodup hxs] at h
  simpa using h

end leanSphincs.Quantum.Sampling
