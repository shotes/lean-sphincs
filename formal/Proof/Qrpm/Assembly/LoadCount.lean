module

public import Proof.Quantum.Decomposition
public import Proof.Quantum.Sponge.PermTail
public import Proof.Quantum.Games.Observe
public import Proof.Quantum.Games.Restriction
public import Proof.Qrpm.Support
public import Proof.Qrpm.SwitchCore

@[expose] public section

/-!
# Capacity loads in the transformed QRPM coordinates, over abstract types

The QRPM permutation is `spongePerm (h, k, k') π = ω_h ∘ σ_k' ∘ π ∘ σ_k` (`Quantum.spongePerm`).
On a state `s` it reads `h` at the capacity `capCell k k' π s` and outputs the rate
`rateOut k π s + h (capCell k k' π s)` (`spongePerm_cell`). For a family `q : L → X × Z` of
distinct inputs (the labels):

* **Rates** (`avg_not_rateInj_le`): the rates `rateOut k π (q a)` collide for at most
  `|L|² / |X|` of the uniform `π`, for every `k` (a pair: `avg_rate_eq_le`, by the swap argument
  `Quantum.Sponge.card_filter_mem_mul_le`).
* **Loads** (`avg_not_capLoad_le`): at distinct rates the cells are translates of `k'` at distinct
  points, so iid uniform; more than `m` labels share a cell for at most `|L|^(m+1) / |Z|^m` of
  the uniform `k'` (`avg_not_capLoad_iid`: a label and `m` others at its value).
* `avg_not_static_le`, `avg_not_static_keys_le`, `avg_not_static_rest_le`: the union, averaged
  over `(π, k')`, over all keys `(h, k, k')` and `π`, and beside any other coordinates on which the
  labels may depend.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

/-! ## Averages of flags as counts -/

section count

variable {T : Type} [Fintype T]

theorem avg_flag_eq_card (P : T → Prop) [DecidablePred P] :
    avg (fun t ↦ flag (P t)) = (Fintype.card T : ℝ≥0∞)⁻¹ * (#(univ.filter P) : ℝ≥0∞) := by
  rw [avg, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : P t <;> simp [h]

/-- `d · #{P} ≤ |T|` gives `Pr[P] ≤ 1 / d`. -/
theorem avg_flag_le_inv_of_card {P : T → Prop} [DecidablePred P] {d : ℕ}
    (h : d * #(univ.filter P) ≤ Fintype.card T) :
    avg (fun t ↦ flag (P t)) ≤ (d : ℝ≥0∞)⁻¹ := by
  rw [avg_flag_eq_card, ENNReal.le_inv_iff_mul_le]
  have hc : #(univ.filter P) ≤ Fintype.card T := card_filter_le _ _
  rcases Nat.eq_zero_or_pos (Fintype.card T) with hN | hN
  · have h0 : #(univ.filter P) = 0 := by omega
    simp [h0]
  · calc (Fintype.card T : ℝ≥0∞)⁻¹ * (#(univ.filter P) : ℝ≥0∞) * d
        = (Fintype.card T : ℝ≥0∞)⁻¹ * ((d * #(univ.filter P) : ℕ) : ℝ≥0∞) := by
          push_cast
          ring
      _ ≤ (Fintype.card T : ℝ≥0∞)⁻¹ * Fintype.card T := by
          gcongr
      _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top _)

end count

/-! ## Rate collisions after a uniform permutation -/

section rate

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- The points of a rate. -/
theorem card_filter_fst_eq (x : X) :
    #(univ.filter fun y : X × Z ↦ y.1 = x) = Fintype.card Z := by
  have h : (univ.filter fun y : X × Z ↦ y.1 = x) =
      (univ : Finset Z).map ⟨fun z ↦ (x, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext y
    obtain ⟨y₁, y₂⟩ := y
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun h ↦ ⟨y₂, by subst h; rfl⟩, fun ⟨_, hz⟩ ↦ (congrArg Prod.fst hz).symm⟩
  rw [h, card_map, card_univ]

/-- Arithmetic of `card_mul_card_filter_rate_eq_le`. -/
theorem mul_le_of_mul_sub_le {x z n P : ℕ} (hx : 1 ≤ x) (h2 : 2 ≤ x * z)
    (h : n * (x * z - 1) ≤ P * (z - 1)) : x * n ≤ P := by
  have hz : x * (z - 1) ≤ x * z - 1 := by
    rw [Nat.mul_sub_one]
    generalize x * z = m at *
    omega
  refine Nat.le_of_mul_le_mul_right (c := x * z - 1) ?_ (by omega)
  calc x * n * (x * z - 1) = x * (n * (x * z - 1)) := Nat.mul_assoc _ _ _
    _ ≤ x * (P * (z - 1)) := Nat.mul_le_mul_left _ h
    _ = P * (x * (z - 1)) := by rw [Nat.mul_left_comm]
    _ ≤ P * (x * z - 1) := Nat.mul_le_mul_left _ hz

/-- **Two points rarely share their rate after a uniform permutation**: for distinct points, at
most `1 / |X|` of the permutations (count form). -/
theorem card_mul_card_filter_rate_eq_le {a b : X × Z} (hab : a ≠ b) :
    Fintype.card X * #(univ.filter fun π : Equiv.Perm (X × Z) ↦ (π a).1 = (π b).1) ≤
      Fintype.card (Equiv.Perm (X × Z)) := by
  have hb : b ∉ ({a} : Finset (X × Z)) := by
    rw [mem_singleton]
    exact hab.symm
  have h := Quantum.Sponge.card_filter_mem_mul_le univ {a} hb
    (fun π ↦ (univ.filter fun y : X × Z ↦ y.1 = (π a).1).erase (π a))
    (Fintype.card Z - 1) (fun _ _ _ _ ↦ mem_univ _)
    (fun π _ σ hσ ↦ by rw [hσ a (mem_singleton_self a)])
    (fun π _ ↦ by rw [card_erase_of_mem (by simp), card_filter_fst_eq])
  have hfilt : (univ.filter fun π : Equiv.Perm (X × Z) ↦
      π b ∈ (univ.filter fun y : X × Z ↦ y.1 = (π a).1).erase (π a)) =
        univ.filter fun π ↦ (π a).1 = (π b).1 :=
    filter_congr fun π _ ↦ by
      rw [mem_erase, mem_filter]
      exact ⟨fun h ↦ h.2.2.symm, fun h ↦ ⟨fun h' ↦ hab (π.injective h').symm, mem_univ _,
        h.symm⟩⟩
  rw [hfilt, card_univ, card_singleton, Fintype.card_prod] at h
  have h2 : 2 ≤ Fintype.card X * Fintype.card Z := by
    rw [← Fintype.card_prod, ← card_pair hab]
    exact card_le_univ _
  have hx : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨a.1⟩
  exact mul_le_of_mul_sub_le hx h2 h

/-- **Two points rarely share their rate after a uniform permutation**: at most `1 / |X|`. -/
theorem avg_rate_eq_le {a b : X × Z} (hab : a ≠ b) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag ((π a).1 = (π b).1)) ≤
      (Fintype.card X : ℝ≥0∞)⁻¹ :=
  avg_flag_le_inv_of_card (card_mul_card_filter_rate_eq_le hab)

/-- **Distinct points rarely collide in rate after a uniform permutation**: at most
`|L|² / |X|` of the permutations. -/
theorem avg_not_injective_rate_le {L : Type} [Fintype L] [DecidableEq L] (q : L → X × Z)
    (hq : Function.Injective q) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective fun a ↦ (π (q a)).1)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hp (x : L × L) : avg (fun π : Equiv.Perm (X × Z) ↦
      flag (x.1 ≠ x.2 ∧ (π (q x.1)).1 = (π (q x.2)).1)) ≤ (Fintype.card X : ℝ≥0∞)⁻¹ := by
    by_cases e : x.1 = x.2
    · exact avg_le fun π ↦ by rw [flag_false fun h ↦ h.1 e]; exact zero_le
    · exact (avg_mono fun π ↦ flag_mono fun h ↦ h.2).trans (avg_rate_eq_le (hq.ne e))
  have h := avg_flag_list (univ : Finset (L × L)).toList _ hp
  rw [length_toList, card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at h
  refine le_trans (avg_mono fun π ↦ flag_mono fun hv ↦ ?_) h
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.mp hv
  exact ⟨(a, b), mem_toList.mpr (mem_univ _), n, e⟩

end rate

/-! ## Loads of iid uniform values -/

section load

variable {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]

/-- **At most `m` labels per cell.** -/
def CapLoad (m : ℕ) (c : L → Z) : Prop :=
  ∀ z, #(univ.filter fun a ↦ c a = z) ≤ m

instance (m : ℕ) (c : L → Z) : Decidable (CapLoad m c) := by
  unfold CapLoad
  infer_instance

/-- **`m + 1` labels at one cell**: off `CapLoad m`, a label and `m` others at its cell. -/
theorem exists_of_not_capLoad {m : ℕ} {c : L → Z} (h : ¬CapLoad m c) :
    ∃ a, ∃ J ∈ (univ.erase a).powersetCard m, ∀ b ∈ J, c b = c a := by
  unfold CapLoad at h
  push Not at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hz)
  have he : m ≤ #((univ.filter fun a ↦ c a = z).erase a) := by
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq he
  have hz₁ : c a = z := (mem_filter.mp ha).2
  refine ⟨a, J, mem_powersetCard.mpr ⟨fun b hb ↦ ?_, hJc⟩, fun b hb ↦ ?_⟩
  · exact mem_erase.mpr ⟨(mem_erase.mp (hJ hb)).1, mem_univ _⟩
  · rw [hz₁]
    exact (mem_filter.mp (mem_erase.mp (hJ hb)).2).2

/-- `|J|` iid uniform values all equal to one further value: `|Z|^-|J|`. -/
theorem avg_flag_eq_on [Nonempty Z] {a : L} {J : Finset L} (ha : a ∉ J) :
    avg (fun u : L → Z ↦ flag (∀ b ∈ J, u b = u a)) =
      ((Fintype.card Z : ℝ≥0∞) ^ J.card)⁻¹ := by
  let r : Option J ↪ L := Function.Embedding.optionElim (Function.Embedding.subtype (· ∈ J)) a
    (by simpa using ha)
  let f : (Option J → Z) → ℝ≥0∞ := fun w ↦ flag (∀ b : J, w (some b) = w none)
  have h1 : avg (fun u : L → Z ↦ flag (∀ b ∈ J, u b = u a)) = avg (fun u : L → Z ↦ f (u ∘ r)) :=
    avg_congr fun u ↦ congrArg flag (propext ⟨fun h b ↦ h b.1 b.2, fun h b hb ↦ h ⟨b, hb⟩⟩)
  let g : Z × (J → Z) → ℝ≥0∞ := fun x ↦ flag (∀ b, x.2 b = x.1)
  have h2 : avg f = avg g := avg_equiv (Equiv.piOptionEquivProd (β := fun _ : Option J ↦ Z)) g
  have h3 : avg g = ((Fintype.card Z : ℝ≥0∞) ^ J.card)⁻¹ := by
    rw [avg_prod]
    refine (avg_congr fun c ↦ ?_).trans (avg_const _)
    rw [avg_congr fun w ↦ congrArg flag (propext (funext_iff (f := w) (g := fun _ ↦ c)).symm),
      avg_flag_point, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  rw [h1, avg_restrict r f, h2, h3]

/-- **More than `m` iid uniform values share a cell** for at most `|L|^(m+1) / |Z|^m`. -/
theorem avg_not_capLoad_iid [Nonempty Z] (m : ℕ) :
    avg (fun u : L → Z ↦ flag (¬CapLoad m u)) ≤
      (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  let S : Finset (Σ _ : L, Finset L) := univ.sigma fun a ↦ (univ.erase a).powersetCard m
  have hp (x : Σ _ : L, Finset L) : avg (fun u : L → Z ↦ flag (x ∈ S ∧ ∀ b ∈ x.2, u b = u x.1)) ≤
      ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hx : x ∈ S
    · obtain ⟨hJ, hc⟩ := mem_powersetCard.mp (mem_sigma.mp hx).2
      have ha : x.1 ∉ x.2 := fun h ↦ (mem_erase.mp (hJ h)).1 rfl
      rw [← hc, ← avg_flag_eq_on ha]
      exact avg_mono fun u ↦ flag_mono fun h ↦ h.2
    · exact avg_le fun u ↦ by rw [flag_false fun h ↦ hx h.1]; exact zero_le
  have h := avg_flag_list S.toList _ hp
  have hS : #S ≤ Fintype.card L ^ (m + 1) := by
    rw [card_sigma]
    calc ∑ a, #((univ.erase a).powersetCard m) ≤ ∑ _a : L, Fintype.card L ^ m :=
          sum_le_sum fun a _ ↦ by
            rw [card_powersetCard]
            exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_univ _) _)
      _ = Fintype.card L ^ (m + 1) := by
          rw [sum_const, card_univ, smul_eq_mul, pow_succ, mul_comm]
  refine le_trans (avg_mono fun u ↦ flag_mono fun hu ↦ ?_) (h.trans ?_)
  · obtain ⟨a, J, hJ, hall⟩ := exists_of_not_capLoad hu
    exact ⟨⟨a, J⟩, mem_toList.mpr (mem_sigma.mpr ⟨mem_univ _, hJ⟩), mem_sigma.mpr ⟨mem_univ _, hJ⟩,
      hall⟩
  · rw [length_toList]
    gcongr
    exact_mod_cast hS

end load

/-! ## Translates of a uniform function at distinct points -/

section translate

variable {L X Z : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype Z]
  [DecidableEq Z] [AddCommGroup Z]

/-- **Translates of a uniform `g` at distinct points `r a`** load a cell with more than `m` labels
for at most `|L|^(m+1) / |Z|^m` of the functions, whatever the translations. -/
theorem avg_not_capLoad_translate (r : L → X) (hr : Function.Injective r) (base : L → Z)
    (m : ℕ) :
    avg (fun g : X → Z ↦ flag (¬CapLoad m fun a ↦ base a + g (r a))) ≤
      (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have h1 := avg_restrict ⟨r, hr⟩ (fun v : L → Z ↦ flag (¬CapLoad m fun a ↦ base a + v a))
  have h2 := avg_equiv (Equiv.piCongrRight fun a ↦ Equiv.addLeft (base a))
    (fun u : L → Z ↦ flag (¬CapLoad m u))
  exact h1.trans_le (h2.trans_le (avg_not_capLoad_iid m))

end translate

/-! ## The cells of the transformed coordinates -/

section cells

variable {X Z : Type} [AddCommGroup Z]

/-- The rate after `π` of a state, under the capacity key `k`. -/
def rateOut (k : X → Z) (π : Equiv.Perm (X × Z)) (s : X × Z) : X :=
  (π (s.1, s.2 + k s.1)).1

/-- **The `h`-cell of a state**: the capacity at which `spongePerm (h, k, k') π` reads `h`. -/
def capCell (k k' : X → Z) (π : Equiv.Perm (X × Z)) (s : X × Z) : Z :=
  (π (s.1, s.2 + k s.1)).2 + k' (rateOut k π s)

/-- The QRPM permutation on a state: the rate `rateOut` plus `h` at `capCell`, and `capCell`. -/
theorem spongePerm_cell [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype Z] [DecidableEq Z]
    (h : Z → X) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (s : X × Z) :
    Quantum.spongePerm (h, k, k') π s =
      (rateOut k π s + h (capCell k k' π s), capCell k k' π s) :=
  rfl

variable {L : Type} [Fintype L] [DecidableEq Z]

/-- The rates of the labels are distinct. -/
def RateInj (k : X → Z) (π : Equiv.Perm (X × Z)) (q : L → X × Z) : Prop :=
  Function.Injective fun a ↦ rateOut k π (q a)

/-- **The static condition**: distinct rates and at most `m` labels per `h`-cell. -/
def Static (m : ℕ) (k k' : X → Z) (π : Equiv.Perm (X × Z)) (q : L → X × Z) : Prop :=
  RateInj k π q ∧ CapLoad m fun a ↦ capCell k k' π (q a)

end cells

section bounds

variable {L X Z : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype Z]
  [DecidableEq Z] [AddCommGroup Z]

/-- **Rate collisions**: for distinct labels and every `k`, at most `|L|² / |X|` of `π`. -/
theorem avg_not_rateInj_le (q : L → X × Z) (hq : Function.Injective q) (k : X → Z) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬RateInj k π q)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ := by
  refine avg_not_injective_rate_le (fun a ↦ ((q a).1, (q a).2 + k (q a).1)) fun a b h ↦ hq ?_
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext h1 (add_right_cancel h2)

/-- **Loads**: at distinct rates, more than `m` labels share an `h`-cell for at most
`|L|^(m+1) / |Z|^m` of `k'`. -/
theorem avg_not_capLoad_le (q : L → X × Z) {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : RateInj k π q) (m : ℕ) :
    avg (fun k' : X → Z ↦ flag (¬CapLoad m fun a ↦ capCell k k' π (q a))) ≤
      (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ :=
  avg_not_capLoad_translate (fun a ↦ rateOut k π (q a)) hR
    (fun a ↦ (π ((q a).1, (q a).2 + k (q a).1)).2) m

/-- **The static fraction** over `(π, k')` for every `k`: rates `|L|² / |X|`, loads
`|L|^(m+1) / |Z|^m`. -/
theorem avg_not_static_le (q : L → X × Z) (hq : Function.Injective q) (k : X → Z) (m : ℕ) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have hpt (π : Equiv.Perm (X × Z)) : avg (fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      flag (¬RateInj k π q) +
        (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hR : RateInj k π q
    · rw [flag_false (not_not_intro hR), zero_add]
      exact (avg_mono fun k' ↦ flag_mono fun h h' ↦ h ⟨hR, h'⟩).trans (avg_not_capLoad_le q hR m)
    · rw [flag_true hR]
      exact (avg_le fun k' ↦ flag_le_one _).trans le_self_add
  calc avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q))
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬RateInj k π q) +
          (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹) := avg_mono hpt
    _ = _ := by rw [avg_add, avg_const]
    _ ≤ _ := add_le_add_left (avg_not_rateInj_le q hq k) _

variable [AddCommGroup X]

/-- **The static fraction over all transformed coordinates** `((h, k, k'), π)`. -/
theorem avg_not_static_keys_le (q : L → X × Z) (hq : Function.Injective q) (m : ℕ) :
    avg (fun ω : Quantum.SpongeKeys X Z × Equiv.Perm (X × Z) ↦
        flag (¬Static m ω.1.2.1 ω.1.2.2 ω.2 q)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  rw [avg_prod, avg_prod]
  refine avg_le fun h ↦ ?_
  rw [avg_prod]
  refine avg_le fun k ↦ ?_
  rw [avg_comm]
  exact avg_not_static_le q hq k m

/-- **The static fraction beside other coordinates `W`** on which the labels' inputs may depend
(e.g. the public parameter and the root), the transformed coordinates being uniform and
independent of them. -/
theorem avg_not_static_rest_le {W : Type} [Fintype W] [Nonempty W] (q : W → L → X × Z)
    (hq : ∀ w, Function.Injective (q w)) (m : ℕ) :
    avg (fun θ : W × (Quantum.SpongeKeys X Z × Equiv.Perm (X × Z)) ↦
        flag (¬Static m θ.2.1.2.1 θ.2.1.2.2 θ.2.2 (q θ.1))) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        (Fintype.card L : ℝ≥0∞) ^ (m + 1) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  rw [avg_prod]
  exact avg_le fun w ↦ avg_not_static_keys_le (q w) (hq w) m

end bounds

end leanSphincs.QuantumGame.Qrpm.Load

end
