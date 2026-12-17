module

public import Proof.Qrpm.Parallel.SparseGreedy
public import Proof.Quantum.Sponge.PermTail

@[expose] public section

/-!
# Separated line hits of a uniform permutation

For fixed lines `x, x'` and `k` capacity pairs `M` whose `2 k` domain points are distinct
(`LineSep`), a uniform permutation gives every pair `(x, a)`, `(x', b)`, `(a, b) ∈ M`, images of
equal rate with probability at most `(|Z| / (N - 2 k)) ^ k`, `N = |X| |Z|`. The images are exposed
two at a time with the swap argument `card_filter_mem_mul_le`: once the images of the other pairs
and of `(x', b)` are fixed, the image of `(x, a)` lands in the `|Z|` points of the required rate
among at least `N - 2 k` unused points. No condition on `π` is assumed.
-/

namespace Quantum.Sponge.Short

open Finset

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- The permutations giving each pair of a separated family `M` images of equal rate, counted
against `N!`. -/
theorem card_forall_line_mul_le (x x' : X) (M : Finset (Z × Z)) (hM : LineSep x x' M) :
    #(univ.filter fun π : Equiv.Perm (X × Z) ↦ ∀ e ∈ M, (π (x, e.1)).1 = (π (x', e.2)).1) *
        (Fintype.card X * Fintype.card Z - 2 * #M) ^ #M ≤
      (Fintype.card X * Fintype.card Z).factorial * Fintype.card Z ^ #M := by
  induction M using Finset.induction_on with
  | empty => simp [Fintype.card_perm, Fintype.card_prod]
  | insert v M hv ih =>
    specialize ih (hM.mono (subset_insert _ _))
    set E := univ.filter fun π : Equiv.Perm (X × Z) ↦
      ∀ e ∈ M, (π (x, e.1)).1 = (π (x', e.2)).1 with hE
    set T : Finset (X × Z) := insert (x', v.2)
      (M.image (fun e ↦ (x, e.1)) ∪ M.image fun e ↦ (x', e.2)) with hT
    have hq : (x, v.1) ∉ T := by
      simp only [hT, mem_insert, mem_union, mem_image, not_or, not_exists, not_and]
      refine ⟨(hM v (mem_insert_self _ _) v (mem_insert_self _ _)).1, fun w hw h ↦ ?_,
        fun w hw h ↦ (hM v (mem_insert_self _ _) w (mem_insert_of_mem hw)).1 h.symm⟩
      have hne : v ≠ w := fun h' ↦ hv (h' ▸ hw)
      exact ((hM v (mem_insert_self _ _) w (mem_insert_of_mem hw)).2 hne).1
        (Prod.mk.inj h).2.symm
    have hTc : #T ≤ 2 * #M + 1 := by
      rw [hT]
      have := card_union_le (M.image fun e ↦ (x, e.1)) (M.image fun e ↦ (x', e.2))
      have := card_image_le (s := M) (f := fun e ↦ (x, e.1))
      have := card_image_le (s := M) (f := fun e ↦ (x', e.2))
      have := card_insert_le (x', v.2)
        (M.image (fun e ↦ (x, e.1)) ∪ M.image fun e ↦ (x', e.2))
      omega
    have key := card_filter_mem_mul_le E T hq
      (fun π ↦ univ.filter fun p : X × Z ↦ p.1 = (π (x', v.2)).1) (Fintype.card Z) ?_ ?_ ?_
    · have heq : (univ.filter fun π : Equiv.Perm (X × Z) ↦
            ∀ e ∈ insert v M, (π (x, e.1)).1 = (π (x', e.2)).1) =
          E.filter fun π ↦ π (x, v.1) ∈ univ.filter fun p : X × Z ↦ p.1 = (π (x', v.2)).1 := by
        ext π
        simp only [hE, mem_filter, mem_univ, true_and, forall_mem_insert]
        exact and_comm
      rw [Fintype.card_prod] at key
      rw [card_insert_of_notMem hv, heq]
      calc _ = #(E.filter fun π ↦ π (x, v.1) ∈ univ.filter fun p : X × Z ↦
              p.1 = (π (x', v.2)).1) *
              (Fintype.card X * Fintype.card Z - 2 * (#M + 1)) *
              (Fintype.card X * Fintype.card Z - 2 * (#M + 1)) ^ #M := by ring
        _ ≤ #(E.filter fun π ↦ π (x, v.1) ∈ univ.filter fun p : X × Z ↦
              p.1 = (π (x', v.2)).1) *
              (Fintype.card X * Fintype.card Z - #T) *
              (Fintype.card X * Fintype.card Z - 2 * #M) ^ #M :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
            (Nat.pow_le_pow_left (by omega) _)
        _ ≤ #E * Fintype.card Z * (Fintype.card X * Fintype.card Z - 2 * #M) ^ #M := by
          gcongr
        _ = (#E * (Fintype.card X * Fintype.card Z - 2 * #M) ^ #M) * Fintype.card Z := by ring
        _ ≤ (Fintype.card X * Fintype.card Z).factorial * Fintype.card Z ^ #M *
              Fintype.card Z := by gcongr
        _ = _ := by ring
    · intro π hπ σ hσ
      simp only [hE, mem_filter, mem_univ, true_and] at hπ ⊢
      intro e he
      rw [hσ (x, e.1) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ he))),
        hσ (x', e.2) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ he)))]
      exact hπ e he
    · intro π _ σ hσ
      rw [hσ (x', v.2) (mem_insert_self _ _)]
    · intro π _
      rw [card_filter_fst_eq]

/-- **Probability of a separated family**: for `k` separated pairs on the lines `x, x'` and
`2 k < N`, the permutations giving every pair images of equal rate number at most
`N! (|Z| / (N - 2 k)) ^ k`. -/
theorem card_forall_line_le (x x' : X) (M : Finset (Z × Z)) (hM : LineSep x x' M)
    (hk : 2 * #M < Fintype.card X * Fintype.card Z) :
    (#(univ.filter fun π : Equiv.Perm (X × Z) ↦ ∀ e ∈ M, (π (x, e.1)).1 = (π (x', e.2)).1) :
        ℝ) ≤
      (Fintype.card (Equiv.Perm (X × Z)) : ℝ) *
        ((Fintype.card Z : ℝ) / (Fintype.card X * Fintype.card Z - 2 * #M)) ^ #M := by
  have hpos : (0 : ℝ) < Fintype.card X * Fintype.card Z - 2 * #M := by
    have : ((2 * #M : ℕ) : ℝ) < ((Fintype.card X * Fintype.card Z : ℕ) : ℝ) := by
      exact_mod_cast hk
    push_cast at this
    linarith
  have h' := (Nat.cast_le (α := ℝ)).2 (card_forall_line_mul_le x x' M hM)
  push_cast [Nat.cast_sub hk.le] at h'
  rw [Fintype.card_perm, Fintype.card_prod, div_pow, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  exact h'

end Quantum.Sponge.Short

end
