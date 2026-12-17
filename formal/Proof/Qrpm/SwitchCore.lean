module

public import Proof.Quantum.Games.Compare

@[expose] public section

/-! Generic switching bound for random permutations: a uniform permutation is replaced, for an
input-determined `u v` and a uniform `v`, by a permutation forced to map `u v` onto `v`. The bound
is stated for an arbitrary forcing map satisfying the factorization contract `havg`; the
predicates are those of `Qrpm.Good`, `Qrpm.Fits` and `Qrpm.UniqueFit`, written out. -/

namespace leanSphincs.QuantumGame.Qrpm

open scoped ENNReal

variable {J S : Type} [Fintype J] [Fintype S] [DecidableEq J] [DecidableEq S]

theorem flag_le_one (P : Prop) : flag P ≤ 1 :=
  (flag_mono fun _ ↦ trivial).trans_eq (flag_true trivial)

theorem avg_finset_sum {T ι : Type} [Fintype T] (s : Finset ι) (F : ι → T → ℝ≥0∞) :
    avg (fun t ↦ ∑ i ∈ s, F i t) = ∑ i ∈ s, avg (F i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

/-- Two injections into `S` differ by a permutation of `S`. -/
theorem exists_perm_of_injective {a b : J → S} (ha : Function.Injective a)
    (hb : Function.Injective b) : ∃ σ : Equiv.Perm S, ∀ j, σ (a j) = b j := by
  classical
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range b} :=
    (Equiv.ofInjective a ha).symm.trans (Equiv.ofInjective b hb)
  refine ⟨e.extendSubtype, fun j ↦ ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (a j) ⟨j, rfl⟩]
  simp [e]

/-- Among the targets of an injection `a`, an injective target `b` maximizes the fitting mass. -/
theorem avg_fits_le (a b c : J → S) (ha : Function.Injective a) (hb : Function.Injective b) :
    avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = c j)) ≤
      avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j)) := by
  by_cases hc : Function.Injective c
  · obtain ⟨σ, hσ⟩ := exists_perm_of_injective hc hb
    rw [← avg_equiv (Equiv.mulLeft σ) (fun π ↦ flag (∀ j, π (a j) = b j))]
    refine le_of_eq (avg_congr fun π ↦ congrArg flag (propext ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩))
    · simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, h j, hσ]
    · apply σ.injective
      simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply] at h
      rw [h j, hσ]
  · refine le_trans (le_of_eq ?_) zero_le
    rw [avg_congr (g := fun _ ↦ 0) fun π ↦ flag_false fun h ↦ hc fun x y hxy ↦
      ha (π.injective (by rw [h x, h y]; exact hxy))]
    simp [avg]

/-- A uniform permutation fits a pair of injections with mass at least `|S| ^ -|J|`. -/
theorem inv_card_le_avg_fits [Nonempty S] (a b : J → S) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    (Fintype.card (J → S) : ℝ≥0∞)⁻¹ ≤ avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j)) := by
  have one : ∀ π : Equiv.Perm S, ∑ c : J → S, flag (∀ j, π (a j) = c j) = 1 := fun π ↦ by
    rw [Finset.sum_eq_single (fun j ↦ π (a j)) (fun c _ hc ↦ flag_false fun h ↦ hc (funext h).symm)
      (by simp), flag_true fun _ ↦ rfl]
  have h1 : 1 ≤ (Fintype.card (J → S) : ℝ≥0∞) *
      avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j)) := by
    calc (1 : ℝ≥0∞) = avg (fun π : Equiv.Perm S ↦ ∑ c : J → S, flag (∀ j, π (a j) = c j)) := by
          rw [avg_congr one, avg_const]
      _ = ∑ c : J → S, avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = c j)) :=
          avg_finset_sum _ _
      _ ≤ ∑ _c : J → S, avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j)) :=
          Finset.sum_le_sum fun c _ ↦ avg_fits_le a b c ha hb
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h0 : (Fintype.card (J → S) : ℝ≥0∞) ≠ 0 := by simp
  calc (Fintype.card (J → S) : ℝ≥0∞)⁻¹ = (Fintype.card (J → S) : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (Fintype.card (J → S) : ℝ≥0∞)⁻¹ * ((Fintype.card (J → S) : ℝ≥0∞) *
        avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j))) := mul_le_mul_right h1 _
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]

/-- Switching lemma for any forcing map with the factorization contract `havg`: a test `F` of a
uniform permutation is bounded by tests `G v` of the forced permutations, when `G v` agrees with
`F` on every permutation fitting the good pair `(u v, v)`. -/
theorem avg_switch_of [Nonempty S]
    (force : (J → S) → (J → S) → Equiv.Perm S → Equiv.Perm S)
    (havg : ∀ a b : J → S, Function.Injective a ∧ Function.Injective b →
      ∀ g : Equiv.Perm S → ℝ≥0∞,
        avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j) * g π) =
          avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (a j) = b j)) *
            avg (fun π ↦ g (force a b π)))
    (u : (J → S) → J → S)
    (hu : ∀ (v w : J → S) (π : Equiv.Perm S),
      (∀ j, π (u v j) = v j) → (∀ j, π (u w j) = w j) → v = w)
    (F : Equiv.Perm S → ℝ≥0∞) (G : (J → S) → Equiv.Perm S → ℝ≥0∞)
    (hF : ∀ π, F π ≤ 1) (hG : ∀ v π, G v π ≤ 1)
    (hFG : ∀ v π, Function.Injective (u v) ∧ Function.Injective v →
      (∀ j, π (u v j) = v j) → F π = G v π) :
    avg F ≤ (avg fun v : J → S ↦ avg fun π ↦ G v (force (u v) v π)) +
      avg (fun v : J → S ↦ flag (¬(Function.Injective (u v) ∧ Function.Injective v))) := by
  let c : ℝ≥0∞ := (Fintype.card (J → S) : ℝ≥0∞)⁻¹
  let X : ℝ≥0∞ := avg fun v : J → S ↦
    flag (Function.Injective (u v) ∧ Function.Injective v) *
      avg fun π ↦ 1 - G v (force (u v) v π)
  -- the disjoint fitting events bound the good part by `avg (1 - F)`
  have hXg : X ≤ avg fun π ↦ 1 - F π := by
    calc X = ∑ v : J → S, c * (flag (Function.Injective (u v) ∧ Function.Injective v) *
          avg fun π ↦ 1 - G v (force (u v) v π)) := by
          simp only [X, c, avg, Finset.mul_sum]
      _ ≤ ∑ v : J → S, avg (fun π ↦ flag (∀ j, π (u v j) = v j) * (1 - F π)) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          by_cases hv : Function.Injective (u v) ∧ Function.Injective v
          · rw [flag_true hv, one_mul]
            calc c * avg (fun π ↦ 1 - G v (force (u v) v π))
                ≤ avg (fun π : Equiv.Perm S ↦ flag (∀ j, π (u v j) = v j)) *
                    avg (fun π ↦ 1 - G v (force (u v) v π)) :=
                  mul_le_mul_left (inv_card_le_avg_fits _ _ hv.1 hv.2) _
              _ = avg (fun π ↦ flag (∀ j, π (u v j) = v j) * (1 - G v π)) :=
                  (havg _ _ hv (fun π ↦ 1 - G v π)).symm
              _ = _ := avg_congr fun π ↦ by
                  by_cases hp : ∀ j, π (u v j) = v j
                  · rw [hFG v π hv hp]
                  · rw [flag_false hp, zero_mul, zero_mul]
          · rw [flag_false hv, zero_mul, mul_zero]
            exact zero_le
      _ = avg (fun π ↦ (∑ v : J → S, flag (∀ j, π (u v j) = v j)) * (1 - F π)) := by
          rw [← avg_finset_sum]
          simp only [Finset.sum_mul]
      _ ≤ avg fun π ↦ 1 - F π := avg_mono fun π ↦ by
          refine (mul_le_mul_left ?_ _).trans_eq (one_mul _)
          by_cases h : ∃ v : J → S, ∀ j, π (u v j) = v j
          · obtain ⟨v, hv⟩ := h
            rw [Finset.sum_eq_single v
              (fun w _ hw ↦ flag_false fun h' ↦ hw (hu w v π h' hv)) (by simp)]
            exact flag_le_one _
          · rw [Finset.sum_eq_zero fun v _ ↦ flag_false fun h' ↦ h ⟨v, h'⟩]
            exact zero_le
  have hFg : avg F + avg (fun π ↦ 1 - F π) = 1 := by
    rw [← avg_add, avg_congr fun π ↦ add_tsub_cancel_of_le (hF π), avg_const]
  have hXtop : X ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hXg.trans (avg_le fun π ↦ tsub_le_self))
  -- pointwise, the good part, the forced test and the bad flag cover `1`
  have hcover : 1 ≤ X + ((avg fun v : J → S ↦ avg fun π ↦ G v (force (u v) v π)) +
      avg (fun v : J → S ↦ flag (¬(Function.Injective (u v) ∧ Function.Injective v)))) := by
    simp only [X]
    rw [← avg_add, ← avg_add]
    refine (avg_const (T := J → S) 1).symm.le.trans (avg_mono fun v ↦ ?_)
    by_cases hv : Function.Injective (u v) ∧ Function.Injective v
    · rw [flag_true hv, one_mul, ← add_assoc, ← avg_add,
        avg_congr fun π ↦ tsub_add_cancel_of_le (hG v (force (u v) v π)), avg_const]
      exact le_self_add
    · rw [flag_false hv, zero_mul, zero_add, flag_true hv]
      exact le_add_self
  refine (ENNReal.add_le_add_iff_right hXtop).1 ?_
  calc avg F + X ≤ avg F + avg (fun π ↦ 1 - F π) := add_le_add le_rfl hXg
    _ = 1 := hFg
    _ ≤ _ := hcover.trans_eq (add_comm _ _)

end leanSphincs.QuantumGame.Qrpm
