module

public import Proof.MultiUser.Reduction.Layout
public import Proof.MultiUser.Infrastructure.Product

@[expose] public section

/-!
# Users with the same seed, and users with the same parameter

In a uniform table, two given users have the same seed with probability `2^-256`
(`average_seed_eq`) and the same parameter with probability `2^-160` (`average_param_eq`). Two
users with the same parameter are told apart by their keys of the randomizers and by the parts of
`sep`; they also agree in the key of the randomizers with probability at most `2^-400`
(`average_param_prf_le`) and in a given part of `sep` with probability at most `2^-320`
(`average_param_lab_le`). So the tables that are not `Good` have probability at most
`N (N - 1) / 2 · (1/2^256 + (1 + |sep|)/2^320)` (`average_not_good_le`).
-/

open ENNReal

namespace leanSphincs.MultiUser.Core

open leanSphincs.MultiUser.Cover

/-! ## Coordinates of a uniform table -/

/-- An injective map takes a given value at one point at most: a uniform point is mapped to it
with probability at most one over the number of points. -/
theorem average_ite_eq_le {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (y : β) :
    average (fun a => if f a = y then (1 : ℝ≥0∞) else 0) ≤ 1 / Fintype.card α := by
  rw [average_indicator]
  refine ENNReal.div_le_div_right ?_ _
  have h : (Finset.univ.filter fun a => f a = y).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => hf (by
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
  exact_mod_cast h

section Coords

variable {κ : Type} [DecidableEq κ] [Fintype κ] {R : κ → Type} [∀ c, Fintype (R c)]
  [∀ c, Nonempty (R c)] {β β' : Type} [DecidableEq β] [DecidableEq β']

/-- Two different coordinates of a uniform table agree, along maps of their values that is
injective at the first, with probability at most one over the number of values of the first. -/
theorem average_coord_eq_le {c d : κ} (hcd : d ≠ c) (f : R c → β) (hf : Function.Injective f)
    (g : R d → β) :
    average (fun T : ∀ c, R c => if f (T c) = g (T d) then (1 : ℝ≥0∞) else 0) ≤
      1 / Fintype.card (R c) := by
  rw [← average_average_update_pi c fun T : ∀ c, R c => if f (T c) = g (T d) then
    (1 : ℝ≥0∞) else 0, average_comm]
  refine average_le_of_le fun T => ?_
  simp only [Function.update_self, Function.update_of_ne hcd]
  exact average_ite_eq_le f hf _

/-- Two pairs of different coordinates of a uniform table agree, along maps of their values that
are injective at the first coordinates, with probability at most the product of the two
bounds. -/
theorem average_coord_eq_and_le {c d c' d' : κ} (hcd : d ≠ c) (hcc' : c' ≠ c) (hcd' : d' ≠ c)
    (hc'd' : d' ≠ c') (f : R c → β) (hf : Function.Injective f) (g : R d → β)
    (f' : R c' → β') (hf' : Function.Injective f') (g' : R d' → β') :
    average (fun T : ∀ c, R c =>
        if f (T c) = g (T d) ∧ f' (T c') = g' (T d') then (1 : ℝ≥0∞) else 0) ≤
      1 / Fintype.card (R c) * (1 / Fintype.card (R c')) := by
  rw [← average_average_update_pi c fun T : ∀ c, R c =>
    if f (T c) = g (T d) ∧ f' (T c') = g' (T d') then (1 : ℝ≥0∞) else 0, average_comm]
  have hpoint : ∀ T : ∀ c, R c,
      average (fun b : R c => if f (Function.update T c b c) = g (Function.update T c b d) ∧
          f' (Function.update T c b c') = g' (Function.update T c b d') then (1 : ℝ≥0∞)
          else 0) ≤
        1 / Fintype.card (R c) * (if f' (T c') = g' (T d') then 1 else 0) := by
    intro T
    simp only [Function.update_self, Function.update_of_ne hcd, Function.update_of_ne hcc',
      Function.update_of_ne hcd']
    by_cases h : f' (T c') = g' (T d')
    · simp only [h, and_true, ite_true, mul_one]
      exact average_ite_eq_le f hf _
    · simp only [h, and_false, ite_false, mul_zero]
      exact (average_const 0).le
  refine (average_mono hpoint).trans ?_
  rw [average_const_mul]
  exact mul_le_mul' le_rfl (average_coord_eq_le hc'd' f' hf' g')

end Coords

/-! ## Pairs of users -/

/-- A function on `Fin N` that is not injective takes the same value at some `u < v`. -/
theorem exists_lt_of_not_injective {N : ℕ} {β : Type} {f : Fin N → β}
    (h : ¬Function.Injective f) : ∃ u v : Fin N, u < v ∧ f u = f v := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨u, v, huv, hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u, v, hlt, huv⟩
  · exact ⟨v, u, hgt, huv.symm⟩

/-- The pairs `u < v` of `Fin N`, counted with a weight. -/
theorem sum_lt_const (N : ℕ) (w : ℝ≥0∞) :
    ∑ v : Fin N, ∑ u : Fin N, (if u < v then w else 0) = (N * (N - 1) / 2 : ℕ) * w := by
  have hinner : ∀ v : Fin N, ∑ u : Fin N, (if u < v then w else 0) = (v.val : ℝ≥0∞) * w := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show (Finset.univ.filter fun u : Fin N => u < v) = Finset.Iio v from by
      ext u
      simp, Fin.card_Iio]
  simp only [hinner]
  rw [← Finset.sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) N,
    Finset.sum_range_id]

/-- An average of a finite sum is the sum of the averages. -/
theorem average_sum_finset {α ι : Type} [Fintype α] (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    average (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, average (g i) := by
  simp only [average, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

/-- A sum of terms of which at most one is not zero is at most a bound on the terms. -/
theorem sum_le_of_unique {ι : Type} [Fintype ι] (f : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hle : ∀ b, f b ≤ c) (huniq : ∀ b b', f b ≠ 0 → f b' ≠ 0 → b = b') : ∑ b, f b ≤ c := by
  classical
  by_cases h : ∃ b, f b ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single b (fun b' _ hne => by
      by_contra h0
      exact hne (huniq b' b h0 hb)) (fun h => absurd (Finset.mem_univ b) h)]
    exact hle b
  · simp only [ne_eq, not_exists, not_not] at h
    simp [h]

/-- An event that implies another holds at most as often. -/
theorem ite_one_le_of_imp {A B : Prop} {_ : Decidable A} {_ : Decidable B} (h : A → B) :
    (if A then (1 : ℝ≥0∞) else 0) ≤ if B then 1 else 0 := by
  by_cases hA : A
  · rw [ite_eq_left hA, ite_eq_left (h hA)]
  · rw [ite_eq_right hA]
    exact zero_le

/-! ## The values of the table -/

variable [Params] {N : ℕ}

theorem card_seedC (u : Fin N) : (Fintype.card (Val (seedC u)) : ℝ≥0∞) = 2 ^ 256 := by
  rw [show Fintype.card (Val (seedC u)) = Fintype.card (BitVec 256) from rfl,
    Fintype.card_bitVec]
  norm_num

theorem card_partC (b : Node N) (t : Tag) :
    (Fintype.card (Val (partC b t)) : ℝ≥0∞) = 2 ^ width b t := by
  rw [show Fintype.card (Val (partC b t)) = Fintype.card (BitVec (width b t)) from rfl,
    Fintype.card_bitVec]
  norm_num

/-- A part of `n` bytes has `2^160` values. -/
theorem card_partC_of_width {b : Node N} {t : Tag} (hw : width b t = digestBits) :
    (Fintype.card (Val (partC b t)) : ℝ≥0∞) = 2 ^ 160 := by
  rw [card_partC, hw, digestBits_eq]

theorem card_paramC (u : Fin N) : (Fintype.card (Val (paramC u)) : ℝ≥0∞) = 2 ^ 160 :=
  card_partC_of_width rfl

theorem card_prfC (u : Fin N) : (Fintype.card (Val (prfC u)) : ℝ≥0∞) = 2 ^ 256 := by
  rw [card_partC]
  rfl

/-- The parts of `sep` are `n` bytes wide. -/
theorem width_of_mem_sep {u : Fin N} {c : Ix × Tag} (hc : c ∈ sep) :
    width (ixNode u c.1) c.2 = digestBits :=
  width_of_sepPart (mem_sep.mp hc)

theorem seedC_ne {u v : Fin N} (huv : u ≠ v) : seedC u ≠ seedC v :=
  fun h => huv (Sum.inl.inj h)

theorem partC_ne_of_user {u v : Fin N} {k k' : Unit ⊕ Ix ⊕ Message} {t t' : Tag} (huv : u ≠ v) :
    partC (u, k) t ≠ partC (v, k') t' :=
  fun h => huv (congrArg Prod.fst (congrArg Prod.fst (Sum.inr.inj h)))

theorem partC_ne_of_node {u v : Fin N} {k k' : Unit ⊕ Ix ⊕ Message} {t t' : Tag} (hk : k ≠ k') :
    partC (u, k) t ≠ partC (v, k') t' :=
  fun h => hk (congrArg Prod.snd (congrArg Prod.fst (Sum.inr.inj h)))

theorem partC_ne_of_tag {b b' : Node N} {t t' : Tag} (ht : t ≠ t') : partC b t ≠ partC b' t' :=
  fun h => ht (congrArg Prod.snd (Sum.inr.inj h))

/-! ## Two users -/

/-- **Two users have the same seed with probability at most `2^-256`.** -/
theorem average_seed_eq_le {u v : Fin N} (huv : u ≠ v) :
    average (fun T : Table N => if seed T u = seed T v then (1 : ℝ≥0∞) else 0) ≤ 1 / 2 ^ 256 := by
  have h := average_coord_eq_le (R := Val (N := N)) (c := seedC u) (d := seedC v)
    (seedC_ne huv.symm) (fun s : MasterSeed => s) Function.injective_id (fun s : MasterSeed => s)
  rw [card_seedC] at h
  exact h

/-- **Two users have the same parameter with probability at most `2^-160`.** -/
theorem average_param_eq_le {u v : Fin N} (huv : u ≠ v) :
    average (fun T : Table N => if param T u = param T v then (1 : ℝ≥0∞) else 0) ≤
      1 / 2 ^ 160 := by
  have h := average_coord_eq_le (R := Val (N := N)) (c := paramC u) (d := paramC v)
    (partC_ne_of_user huv.symm) (fun s : PublicParameter => s) Function.injective_id
    (fun s : PublicParameter => s)
  rw [card_paramC] at h
  exact h

theorem inv_mul_inv_le (a b c : ℕ) (h : c ≤ a + b) :
    (1 : ℝ≥0∞) / 2 ^ a * (1 / 2 ^ b) ≤ 1 / 2 ^ c := by
  simp only [one_div]
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← pow_add]
  exact ENNReal.inv_le_inv.mpr (pow_le_pow_right₀ (by norm_num) h)

/-- **Two users have the same parameter and the same key of the randomizers** with probability at
most `2^-400`, so at most `2^-320`. -/
theorem average_param_prf_le {u v : Fin N} (huv : u ≠ v) :
    average (fun T : Table N =>
        if param T u = param T v ∧ prf T u = prf T v then (1 : ℝ≥0∞) else 0) ≤ 1 / 2 ^ 320 := by
  have h := average_coord_eq_and_le (R := Val (N := N)) (c := paramC u) (d := paramC v)
    (c' := prfC u) (d' := prfC v) (partC_ne_of_user huv.symm) (partC_ne_of_tag (by simp))
    (partC_ne_of_user huv.symm) (partC_ne_of_user huv.symm)
    (fun s : PublicParameter => s) Function.injective_id (fun s : PublicParameter => s)
    (fun s : HashOutput => s) Function.injective_id (fun s : HashOutput => s)
  rw [card_paramC, card_prfC] at h
  exact h.trans (inv_mul_inv_le 160 256 320 (by norm_num))

/-- **Two users have the same parameter and the same part of `sep`** with probability at most
`2^-320`. -/
theorem average_param_lab_le {u v : Fin N} (huv : u ≠ v) {c : Ix × Tag} (hc : c ∈ sep) :
    average (fun T : Table N =>
        if param T u = param T v ∧ lab T u c.1 c.2 = lab T v c.1 c.2 then (1 : ℝ≥0∞) else 0) ≤
      1 / 2 ^ 320 := by
  have hw := width_of_mem_sep (u := u) hc
  have h := average_coord_eq_and_le (R := Val (N := N)) (c := paramC u) (d := paramC v)
    (c' := partC (ixNode u c.1) c.2) (d' := partC (ixNode v c.1) c.2) (partC_ne_of_user huv.symm)
    (partC_ne_of_node (by simp)) (partC_ne_of_user huv.symm)
    (partC_ne_of_user huv.symm)
    (fun s : PublicParameter => s) Function.injective_id (fun s : PublicParameter => s)
    (fun s : Val (partC (ixNode u c.1) c.2) => asDigest s)
    (fun _ _ hxy => asDigest_injective hw.le hxy)
    (fun s : Val (partC (ixNode v c.1) c.2) => asDigest s)
  rw [card_paramC, card_partC_of_width hw] at h
  exact h.trans (inv_mul_inv_le 160 160 320 (by norm_num))

/-! ## Tables that are not good -/

/-- What makes two users of a table bad: the same seed, or the same parameter and the same key of
the randomizers or the same part of `sep`. -/
def Clash (T : Table N) (u v : Fin N) : Prop :=
  seed T u = seed T v ∨ param T u = param T v ∧
    (prf T u = prf T v ∨ ∃ c ∈ sep, lab T u c.1 c.2 = lab T v c.1 c.2)

theorem Clash.symm {T : Table N} {u v : Fin N} (h : Clash T u v) : Clash T v u := by
  rcases h with h | ⟨hP, h | ⟨c, hc, h⟩⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hP.symm, Or.inl h.symm⟩
  · exact Or.inr ⟨hP.symm, Or.inr ⟨c, hc, h.symm⟩⟩

/-- A table that is not good has two users that clash. -/
theorem exists_clash {T : Table N} (hT : ¬Good T) : ∃ u v : Fin N, u < v ∧ Clash T u v := by
  by_cases hs : Function.Injective (seed T)
  · have h2 : ¬∀ u v : Fin N, u ≠ v → param T u = param T v →
        prf T u ≠ prf T v ∧ ∀ c ∈ sep, lab T u c.1 c.2 ≠ lab T v c.1 c.2 :=
      fun h => hT ⟨hs, h⟩
    simp only [not_forall] at h2
    obtain ⟨u, v, huv, hP, h⟩ := h2
    have hclash : Clash T u v := by
      refine Or.inr ⟨hP, ?_⟩
      by_cases hprf : prf T u = prf T v
      · exact Or.inl hprf
      · refine Or.inr ?_
        by_contra hex
        exact h ⟨hprf, fun c hc heq => hex ⟨c, hc, heq⟩⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, hclash⟩
    · exact ⟨v, u, hgt, hclash.symm⟩
  · obtain ⟨u, v, huv, h⟩ := exists_lt_of_not_injective hs
    exact ⟨u, v, huv, Or.inl h⟩

open Classical in
/-- The weight of the clashes of two users: one for the seeds, one for the keys of the
randomizers, one for every part of `sep`. -/
noncomputable def clashWeight (u v : Fin N) (T : Table N) : ℝ≥0∞ :=
  (if seed T u = seed T v then (1 : ℝ≥0∞) else 0) +
    (if param T u = param T v ∧ prf T u = prf T v then 1 else 0) +
    ∑ c ∈ sep, if param T u = param T v ∧ lab T u c.1 c.2 = lab T v c.1 c.2 then 1 else 0

theorem one_le_clashWeight {T : Table N} {u v : Fin N} (h : Clash T u v) :
    1 ≤ clashWeight u v T := by
  classical
  unfold clashWeight
  rcases h with h | ⟨hP, h | ⟨c, hc, h⟩⟩
  · exact le_trans (le_of_eq (ite_eq_left h).symm) (le_trans le_self_add le_self_add)
  · exact le_trans (le_of_eq (ite_eq_left (⟨hP, h⟩ : param T u = param T v ∧ prf T u = prf T v)).symm)
      (le_trans le_add_self le_self_add)
  · refine le_trans ?_ le_add_self
    refine le_trans ?_ (Finset.single_le_sum (f := fun c : Ix × Tag =>
      if param T u = param T v ∧ lab T u c.1 c.2 = lab T v c.1 c.2 then (1 : ℝ≥0∞) else 0)
      (fun _ _ => zero_le) hc)
    exact le_of_eq (ite_eq_left ⟨hP, h⟩).symm

/-- The clashes of two users, on average. -/
theorem average_clashWeight_le {u v : Fin N} (huv : u ≠ v) :
    average (clashWeight u v) ≤ 1 / 2 ^ 256 + (1 + sep.card) / 2 ^ 320 := by
  classical
  unfold clashWeight
  rw [average_add, average_add, average_sum_finset]
  have hsep : ∑ c ∈ sep, average (fun T : Table N =>
      if param T u = param T v ∧ lab T u c.1 c.2 = lab T v c.1 c.2 then (1 : ℝ≥0∞) else 0) ≤
      sep.card * (1 / 2 ^ 320) := by
    refine (Finset.sum_le_sum fun c hc => average_param_lab_le huv hc).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (add_le_add (add_le_add (average_seed_eq_le huv) (average_param_prf_le huv)) hsep).trans
    (le_of_eq ?_)
  rw [add_assoc, ENNReal.add_div, mul_one_div]

open Classical in
/-- **A uniform table is not good with probability at most
`N (N - 1) / 2 · (1/2^256 + (1 + |sep|)/2^320)`.** -/
theorem average_not_good_le :
    average (fun T : Table N => if Good T then (0 : ℝ≥0∞) else 1) ≤
      (N * (N - 1) / 2 : ℕ) * (1 / 2 ^ 256 + (1 + sep.card) / 2 ^ 320) := by
  have hpoint : ∀ T : Table N, (if Good T then (0 : ℝ≥0∞) else 1) ≤
      ∑ v : Fin N, ∑ u : Fin N, (if u < v then clashWeight u v T else 0) := by
    intro T
    by_cases hT : Good T
    · rw [ite_eq_left hT]
      exact zero_le
    · rw [ite_eq_right hT]
      obtain ⟨u, v, huv, h⟩ := exists_clash hT
      refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin N => ∑ u : Fin N,
        (if u < v then clashWeight u v T else 0)) (fun _ _ => zero_le) (Finset.mem_univ v))
      refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin N =>
        (if u < v then clashWeight u v T else 0)) (fun _ _ => zero_le) (Finset.mem_univ u))
      rw [ite_eq_left huv]
      exact one_le_clashWeight h
  refine (average_mono hpoint).trans ?_
  rw [average_sum_finset]
  simp only [average_sum_finset]
  rw [← sum_lt_const N]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => ?_
  by_cases huv : u < v
  · simp only [ite_eq_left huv]
    exact average_clashWeight_le (ne_of_lt huv)
  · simp only [ite_eq_right huv]
    exact (average_const 0).le

end leanSphincs.MultiUser.Core

end
