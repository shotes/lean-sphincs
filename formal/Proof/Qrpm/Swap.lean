module

public import Proof.Qrpm.Plan

@[expose] public section

namespace leanSphincs.QuantumGame.Qrpm

open scoped ENNReal

section Chain

variable {J S : Type} [DecidableEq S]

/-- Composite of transpositions sending `a j` to `b j` for every `j ∈ l`. -/
def swapChain (a b : J → S) : List J → Equiv.Perm S
  | [] => 1
  | j :: l => Equiv.swap (swapChain a b l (a j)) (b j) * swapChain a b l

theorem swapChain_moved (a b : J → S) (l : List J) {x : S} (hx : swapChain a b l x ≠ x) :
    (∃ j, a j = x) ∨ ∃ j, b j = x := by
  induction l with
  | nil => exact absurd rfl hx
  | cons j l ih =>
    by_cases h : swapChain a b l x = x
    · simp only [swapChain, Equiv.Perm.mul_apply] at hx
      rw [h] at hx
      rcases eq_or_ne x (swapChain a b l (a j)) with hc | hc
      · exact Or.inl ⟨j, (swapChain a b l).injective (hc.symm.trans h.symm)⟩
      · rcases eq_or_ne x (b j) with hb | hb
        · exact Or.inr ⟨j, hb.symm⟩
        · exact absurd (Equiv.swap_apply_of_ne_of_ne hc hb) hx
    · exact ih h

theorem swapChain_fits {a b : J → S} (ha : Function.Injective a) (hb : Function.Injective b)
    (l : List J) : ∀ j ∈ l, swapChain a b l (a j) = b j := by
  induction l with
  | nil => intro j hj; cases hj
  | cons i l ih =>
    intro j hj
    simp only [swapChain, Equiv.Perm.mul_apply]
    rcases List.mem_cons.1 hj with rfl | hj
    · exact Equiv.swap_apply_left _ _
    · have hl := ih j hj
      by_cases hij : i = j
      · subst hij
        rw [hl]
        exact Equiv.swap_apply_left _ _
      · rw [hl]
        refine Equiv.swap_apply_of_ne_of_ne (fun e ↦ hij ?_) (fun e ↦ hij (hb e).symm)
        exact ha ((swapChain a b l).injective (e.symm.trans hl.symm))

theorem swapChain_self (a : J → S) (l : List J) : swapChain a a l = 1 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [swapChain, ih, Equiv.Perm.one_apply, Equiv.swap_self, mul_one]
    rfl

private theorem moved_of_symm (σ π : Equiv.Perm S) {y : S}
    (hy : π.symm y ≠ (σ * π).symm y) : σ y ≠ y := by
  intro e
  apply hy
  rw [eq_comm, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  exact e.symm

end Chain

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S] [Nonempty S]

/-- Repair `π` on the inputs `u`, so that it sends `u j` to `v j`. The repair is
`swapChain (π ∘ u) v` and is applied only to good (injective) pairs; otherwise `π`
is returned unchanged. -/
noncomputable def force (u v : J → S) (π : Equiv.Perm S) : Equiv.Perm S := by
  classical
  exact if Good u v then swapChain (π ∘ u) v Finset.univ.toList * π else π

theorem force_good {u v : J → S} (h : Good u v) (π : Equiv.Perm S) :
    force u v π = swapChain (π ∘ u) v Finset.univ.toList * π := by
  unfold force
  simp only [h, ↓reduceIte]

theorem force_bad {u v : J → S} (h : ¬Good u v) (π : Equiv.Perm S) : force u v π = π := by
  unfold force
  simp only [h, ↓reduceIte]

theorem force_fits {u v : J → S} (h : Good u v) (π : Equiv.Perm S) : Fits u v (force u v π) := by
  intro j
  have h' : Function.Injective u ∧ Function.Injective v := h
  rw [force_good h, Equiv.Perm.mul_apply]
  exact swapChain_fits (π.injective.comp h'.1) h'.2 _ j
    (Finset.mem_toList.2 (Finset.mem_univ j))

theorem force_of_fits {u v : J → S} {π : Equiv.Perm S} (hf : Fits u v π) : force u v π = π := by
  by_cases h : Good u v
  · have e : ⇑π ∘ u = v := funext fun j ↦ hf j
    rw [force_good h, e, swapChain_self, one_mul]
  · exact force_bad h π

theorem force_forward (u v : J → S) (π : Equiv.Perm S) (x : S) (hx : π x ≠ force u v π x) :
    (∃ j, u j = x) ∨ ∃ j, v j = π x := by
  by_cases h : Good u v
  · rw [force_good h, Equiv.Perm.mul_apply] at hx
    rcases swapChain_moved _ _ _ (Ne.symm hx) with ⟨j, hj⟩ | hj
    · exact Or.inl ⟨j, π.injective hj⟩
    · exact Or.inr hj
  · rw [force_bad h] at hx
    exact absurd rfl hx

theorem force_inverse (u v : J → S) (π : Equiv.Perm S) (y : S)
    (hy : π.symm y ≠ (force u v π).symm y) : (∃ j, u j = π.symm y) ∨ ∃ j, v j = y := by
  by_cases h : Good u v
  · rw [force_good h] at hy
    rcases swapChain_moved _ _ _ (moved_of_symm _ _ hy) with ⟨j, hj⟩ | hj
    · exact Or.inl ⟨j, (Equiv.eq_symm_apply π).2 hj⟩
    · exact Or.inr hj
  · rw [force_bad h] at hy
    exact absurd rfl hy

/-- `force` commutes with right multiplication by permutations fixing every `u j`. -/
theorem force_mul {u v : J → S} (π ρ : Equiv.Perm S) (hρ : ∀ j, ρ (u j) = u j) :
    force u v (π * ρ) = force u v π * ρ := by
  by_cases h : Good u v
  · have e : ⇑(π * ρ) ∘ u = ⇑π ∘ u := funext fun j ↦ by
      rw [Function.comp_apply, Function.comp_apply, Equiv.Perm.mul_apply, hρ j]
    rw [force_good h, force_good h, e, mul_assoc]
  · rw [force_bad h, force_bad h]

/-- Pointwise stabiliser of `u`. -/
noncomputable def stab (u : J → S) : Finset (Equiv.Perm S) := by
  classical
  exact Finset.univ.filter fun ρ ↦ ∀ j, ρ (u j) = u j

/-- Permutations fitting `u ↦ v`. -/
noncomputable def fitting (u v : J → S) : Finset (Equiv.Perm S) := by
  classical
  exact Finset.univ.filter fun π ↦ ∀ j, π (u j) = v j

theorem mem_stab {u : J → S} {ρ : Equiv.Perm S} : ρ ∈ stab u ↔ ∀ j, ρ (u j) = u j := by
  unfold stab
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ρ)

theorem mem_fitting {u v : J → S} {π : Equiv.Perm S} : π ∈ fitting u v ↔ Fits u v π := by
  unfold fitting
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ π)

/-- Left translation by a fitting permutation maps the stabiliser onto the fitting set. -/
theorem sum_stab_shift {u v : J → S} {τ : Equiv.Perm S} (hτ : Fits u v τ)
    (g : Equiv.Perm S → ℝ≥0∞) : ∑ ρ ∈ stab u, g (τ * ρ) = ∑ σ ∈ fitting u v, g σ := by
  refine Finset.sum_nbij' (fun ρ ↦ τ * ρ) (fun σ ↦ τ⁻¹ * σ) ?_ ?_ ?_ ?_ ?_
  · intro ρ hρ
    rw [mem_stab] at hρ
    rw [mem_fitting]
    intro j
    rw [Equiv.Perm.mul_apply, hρ j]
    exact hτ j
  · intro σ hσ
    rw [mem_fitting] at hσ
    rw [mem_stab]
    intro j
    rw [Equiv.Perm.mul_apply, hσ j, ← hτ j]
    exact τ.symm_apply_apply (u j)
  · intro ρ _
    exact inv_mul_cancel_left τ ρ
  · intro σ _
    exact mul_inv_cancel_left τ σ
  · intro ρ _
    rfl

private theorem sum_flag_mul {T : Type} [Fintype T] (P : T → Prop) (s : Finset T)
    (hs : ∀ t, t ∈ s ↔ P t) (g : T → ℝ≥0∞) : ∑ t, flag (P t) * g t = ∑ t ∈ s, g t := by
  calc ∑ t, flag (P t) * g t = ∑ t ∈ s, flag (P t) * g t :=
        (Finset.sum_subset (Finset.subset_univ s) fun t _ ht ↦ by
          rw [flag_false fun hp ↦ ht ((hs t).2 hp), zero_mul]).symm
    _ = ∑ t ∈ s, g t := Finset.sum_congr rfl fun t ht ↦ by rw [flag_true ((hs t).1 ht), one_mul]

private theorem sum_one_card {T : Type} (s : Finset T) :
    ∑ _t ∈ s, (1 : ℝ≥0∞) = (s.card : ℝ≥0∞) := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem card_stab {u v : J → S} (h : Good u v) :
    ((stab u).card : ℝ≥0∞) = ((fitting u v).card : ℝ≥0∞) := by
  rw [← sum_one_card, ← sum_one_card]
  exact sum_stab_shift (force_fits h 1) fun _ ↦ 1

theorem card_mul_sum_force {u v : J → S} (h : Good u v) (f : Equiv.Perm S → ℝ≥0∞) :
    ((fitting u v).card : ℝ≥0∞) * ∑ π, f (force u v π) =
      (Fintype.card (Equiv.Perm S) : ℝ≥0∞) * ∑ σ ∈ fitting u v, f σ := by
  calc ((fitting u v).card : ℝ≥0∞) * ∑ π, f (force u v π)
      = ∑ _ρ ∈ stab u, ∑ π, f (force u v π) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_stab h]
    _ = ∑ ρ ∈ stab u, ∑ π, f (force u v (π * ρ)) :=
        Finset.sum_congr rfl fun ρ _ ↦ (Equiv.sum_comp (Equiv.mulRight ρ) _).symm
    _ = ∑ ρ ∈ stab u, ∑ π, f (force u v π * ρ) :=
        Finset.sum_congr rfl fun ρ hρ ↦ Finset.sum_congr rfl fun π _ ↦ by
          rw [force_mul π ρ (mem_stab.1 hρ)]
    _ = ∑ π, ∑ ρ ∈ stab u, f (force u v π * ρ) := Finset.sum_comm
    _ = ∑ _π : Equiv.Perm S, ∑ σ ∈ fitting u v, f σ :=
        Finset.sum_congr rfl fun π _ ↦ sum_stab_shift (force_fits h π) f
    _ = (Fintype.card (Equiv.Perm S) : ℝ≥0∞) * ∑ σ ∈ fitting u v, f σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem avg_force {u v : J → S} (h : Good u v) (f : Equiv.Perm S → ℝ≥0∞) :
    avg (fun π ↦ flag (Fits u v π) * f π) =
      avg (fun π ↦ flag (Fits u v π)) * avg (fun π ↦ f (force u v π)) := by
  have hflag : ∑ π, flag (Fits u v π) = ((fitting u v).card : ℝ≥0∞) := by
    rw [← sum_one_card, ← sum_flag_mul _ _ (fun _ ↦ mem_fitting) fun _ ↦ 1]
    simp only [mul_one]
  have h0 : (Fintype.card (Equiv.Perm S) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ht : (Fintype.card (Equiv.Perm S) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [avg]
  rw [sum_flag_mul _ _ (fun _ ↦ mem_fitting) f, hflag, mul_mul_mul_comm,
    card_mul_sum_force h f, mul_assoc, ← mul_assoc _ _ (∑ σ ∈ fitting u v, f σ),
    ENNReal.inv_mul_cancel h0 ht, one_mul]

end leanSphincs.QuantumGame.Qrpm
