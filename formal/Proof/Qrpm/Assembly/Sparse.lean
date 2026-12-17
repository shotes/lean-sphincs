module

public import Proof.Qrpm.Assembly.LoadKeccak

@[expose] public section

/-!
# Sparse columns of a uniform permutation

For a permutation `π` of `X × Z`, the *column* of a rate `x` towards a rate `y` is the set of
capacities `z` with `(π (x, z)).1 = y`. `Thin π` asks every column to hold at most four points.

* `card_column_mul_le`: a fixed set `A` of capacities lands in the column of `y` for at most
  `|Z|.descFactorial |A| / N.descFactorial |A|` of the permutations, `N = |X × Z|`
  (`Quantum.Sponge.card_forall_mem_mul_descFactorial_le`, the swap argument iterated over the
  exposed points).
* `card_not_thinG_mul_le`: the union over `x`, `y` and the five-point sets `A`, over generic finite
  `X`, `Z`.
* `avg_not_thin` (**Keccak sizes**): `Thin` fails for at most
  `2^(2·1088 + 5·512 + 5·512 - 5·1599) = 2^-699 ≤ 2^-600` of the permutations.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Live

open Load

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- The permutations sending the points `(x, z)`, `z ∈ A`, into the rate `y`. -/
theorem card_column_mul_le (x y : X) (A : Finset Z) :
    #(univ.filter fun π : Equiv.Perm (X × Z) ↦ ∀ z ∈ A, (π (x, z)).1 = y) *
        (Fintype.card (X × Z)).descFactorial #A ≤
      (Fintype.card (X × Z)).factorial * (Fintype.card Z).descFactorial #A := by
  let f : Z ↪ X × Z := ⟨fun z ↦ (x, z), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have h := Quantum.Sponge.card_forall_mem_mul_descFactorial_le
    (univ.filter fun o : X × Z ↦ o.1 = y) (A.map f)
  rw [card_map, card_filter_fst_eq] at h
  have he : (univ.filter fun π : Equiv.Perm (X × Z) ↦ ∀ z ∈ A, (π (x, z)).1 = y) =
      univ.filter fun π : Equiv.Perm (X × Z) ↦
        ∀ t ∈ A.map f, π t ∈ univ.filter fun o : X × Z ↦ o.1 = y :=
    filter_congr fun π _ ↦ by
      simp only [forall_mem_map, mem_filter, mem_univ, true_and]
      exact Iff.rfl
  rw [he]
  exact h

/-- **Some column holds five points**, counted against `N!` and `N.descFactorial 5`. -/
theorem card_not_thinG_mul_le :
    #(univ.filter fun π : Equiv.Perm (X × Z) ↦
        ¬∀ x y : X, #(univ.filter fun z : Z ↦ (π (x, z)).1 = y) ≤ 4) *
        (Fintype.card (X × Z)).descFactorial 5 ≤
      (Fintype.card (X × Z)).factorial *
        (Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5) := by
  set N := Fintype.card (X × Z)
  let I : Finset ((X × X) × Finset Z) := (univ : Finset (X × X)) ×ˢ (univ : Finset Z).powersetCard 5
  let E : (X × X) × Finset Z → Finset (Equiv.Perm (X × Z)) := fun i ↦
    univ.filter fun π ↦ ∀ z ∈ i.2, (π (i.1.1, z)).1 = i.1.2
  have hsub : (univ.filter fun π : Equiv.Perm (X × Z) ↦
      ¬∀ x y : X, #(univ.filter fun z : Z ↦ (π (x, z)).1 = y) ≤ 4) ⊆ I.biUnion E := by
    intro π hπ
    simp only [mem_filter, mem_univ, true_and, not_forall, not_le] at hπ
    obtain ⟨x, y, hxy⟩ := hπ
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq (s := univ.filter fun z : Z ↦ (π (x, z)).1 = y)
      (n := 5) hxy
    refine mem_biUnion.mpr ⟨((x, y), A), mem_product.mpr ⟨mem_univ _,
      mem_powersetCard.mpr ⟨subset_univ _, hAc⟩⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, fun z hz ↦ (mem_filter.mp (hA hz)).2⟩
  have hI : #I ≤ Fintype.card X ^ 2 * Fintype.card Z ^ 5 := by
    rw [card_product, card_univ, card_powersetCard, card_univ, Fintype.card_prod, sq]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  calc _ ≤ (∑ i ∈ I, #(E i)) * N.descFactorial 5 :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ i ∈ I, #(E i) * N.descFactorial 5 := sum_mul _ _ _
    _ ≤ ∑ _i ∈ I, N.factorial * (Fintype.card Z).descFactorial 5 := sum_le_sum fun i hi ↦ by
        have h := card_column_mul_le i.1.1 i.1.2 i.2
        rwa [(mem_powersetCard.mp (mem_product.mp hi).2).2] at h
    _ = #I * (N.factorial * (Fintype.card Z).descFactorial 5) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card X ^ 2 * Fintype.card Z ^ 5) * (N.factorial * Fintype.card Z ^ 5) :=
        Nat.mul_le_mul hI (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
    _ = _ := by ring

/-- **Some column holds five points** for at most `1 / d` of the permutations, once
`d · |X|² |Z|^10 ≤ N.descFactorial 5`. -/
theorem avg_not_thinG_le {d : ℕ}
    (hM : 0 < Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5)
    (hd : d * (Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5) ≤
      (Fintype.card (X × Z)).descFactorial 5) :
    avg (fun π : Equiv.Perm (X × Z) ↦
        flag (¬∀ x y : X, #(univ.filter fun z : Z ↦ (π (x, z)).1 = y) ≤ 4)) ≤
      (d : ℝ≥0∞)⁻¹ := by
  refine avg_flag_le_inv_of_card ?_
  rw [Fintype.card_perm]
  have h := card_not_thinG_mul_le (X := X) (Z := Z)
  set M := Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5
  set c := #(univ.filter fun π : Equiv.Perm (X × Z) ↦
    ¬∀ x y : X, #(univ.filter fun z : Z ↦ (π (x, z)).1 = y) ≤ 4)
  refine Nat.le_of_mul_le_mul_right ?_ hM
  calc d * c * M = c * (d * M) := by ring
    _ ≤ c * (Fintype.card (X × Z)).descFactorial 5 := Nat.mul_le_mul_left _ hd
    _ ≤ _ := h

end generic

open QuantumBridge

/-- **Thin columns**: for every rate `x` and target rate `y`, at most four capacities `z` send
`(x, z)` to the rate `y`. -/
def Thin (π : Equiv.Perm (X × Z)) : Prop :=
  ∀ x y : X, (Finset.univ.filter (fun z : Z ↦ (π (x, z)).1 = y)).card ≤ 4

theorem card_keccak : Fintype.card (X × Z) = 2 ^ 1600 := by
  rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]

theorem descFactorial_keccak : 2 ^ (1599 * 5) ≤ (Fintype.card (X × Z)).descFactorial 5 := by
  refine le_trans ?_ (Nat.pow_sub_le_descFactorial _ _)
  rw [pow_mul, card_keccak]
  refine pow_le_pow_left₀ (Nat.zero_le _) ?_ _
  have h2 : (2 : ℕ) ^ 1600 = 2 * 2 ^ 1599 := by rw [pow_succ, mul_comm]
  have h4 : 4 ≤ (2 : ℕ) ^ 1599 :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [h2]
  generalize (2 : ℕ) ^ 1599 = t at h4 ⊢
  omega

/-- **Columns of a uniform Keccak permutation are thin** but for `2^-600` of the permutations
(`2^(2·1088 + 10·512 - 5·1599) = 2^-699`). -/
theorem avg_not_thin :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Thin π)) ≤ ((2 : ℝ≥0∞) ^ 600)⁻¹ := by
  have hM : 0 < Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5 := by
    rw [card_rate, card_capacity]
    positivity
  have hd : 2 ^ 600 * (Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5) ≤
      (Fintype.card (X × Z)).descFactorial 5 := by
    calc 2 ^ 600 * (Fintype.card X ^ 2 * Fintype.card Z ^ 5 * Fintype.card Z ^ 5)
        = 2 ^ (600 + (1088 * 2 + 512 * 5 + 512 * 5)) := by
          rw [card_rate, card_capacity, pow_add, pow_add, pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (1599 * 5) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := descFactorial_keccak
  have h := avg_not_thinG_le (X := X) (Z := Z) hM hd
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end leanSphincs.QuantumGame.Qrpm.Live

end
