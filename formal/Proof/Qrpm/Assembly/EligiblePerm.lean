module

public import Proof.Qrpm.Assembly.PathsBad
public import Proof.Qrpm.Assembly.LoadSelf

@[expose] public section

/-!
# Two labels meeting two cells of a uniform permutation

Generic estimates for the eligible incidence of `H_msg` labels with the structural hardwire
(`EligibleStruct`). A label at the permutation input `q` *meets* a round entered at `p` when the
outputs share their rate (the round's `k'` row) or their capacity after `k'` (the round's `h`
cell): `Meet π k' q p`.

* `avg_perm_fiber_le`: two fixed distinct points of a uniform permutation fall into the same fiber
  of a map with fibers of at most `n` points for at most `n / (|X × Z| - 1)` of the permutations
  (the swap argument of `Sponge.card_filter_mem_mul_le`); `avg_perm_rate_le` for the rate,
  `|Z| / (|X × Z| - 1)`.
* `avg_meet_pair` (**two labels, two rounds**): for distinct label points `q₁ ≠ q₂`, each apart
  from the round points `p₁, p₂` (which may coincide), both meetings hold for at most
  `|Z|^-2 + 5 |Z| / (|X × Z| - 1)` of `(π, k')`. Off the five rate collisions involving a label, the
  two capacity equalities pin `k'` at the two distinct label rates against `k'` at the round rates
  (`avg_flag_targets`).
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Paths

section generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [AddCommGroup Z]

/-- **Two distinct points of a uniform permutation in one fiber** of `g`, fibers of at most `n`. -/
theorem avg_perm_fiber_le {W : Type} [DecidableEq W] (g : X × Z → W) {n : ℕ}
    (hg : ∀ w, #(univ.filter fun o ↦ g o = w) ≤ n) {ι ι' : X × Z} (hne : ι ≠ ι')
    (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (g (π ι) = g (π ι'))) ≤
      (n : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have key := Quantum.Sponge.card_filter_mem_mul_le (Finset.univ : Finset (Equiv.Perm (X × Z)))
    {ι'} (q := ι) (by simpa using hne) (fun π ↦ Finset.univ.filter fun o ↦ g o = g (π ι')) n
    (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun π _ σ hσ ↦ by rw [hσ ι' (Finset.mem_singleton_self _)])
    (fun π _ ↦ hg _)
  simp only [Finset.card_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_univ] at key
  rw [avg_flag_eq_card]
  set c := (Finset.univ.filter fun π : Equiv.Perm (X × Z) ↦ g (π ι) = g (π ι')).card
  have hd : ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (X × Z) - 1 := by omega
    exact_mod_cast this.ne'
  have hc : (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) ≠ 0 := by
    have : 0 < Fintype.card (Equiv.Perm (X × Z)) := Fintype.card_pos
    exact_mod_cast this.ne'
  have hk : (c : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) ≤
      (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * n := by exact_mod_cast key
  have hn : (c : ℝ≥0∞) ≤ (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * n *
      ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl (ENNReal.natCast_ne_top _))).mpr hk
  calc (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)⁻¹ * c
      ≤ (Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞)⁻¹ *
          ((Fintype.card (Equiv.Perm (X × Z)) : ℝ≥0∞) * n *
            ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := mul_le_mul_right hn _
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul]

theorem card_fst_fiber_le (x : X) :
    #(univ.filter fun o : X × Z ↦ o.1 = x) ≤ Fintype.card Z := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    fun o ho o' ho' e ↦ ?_
  have h1 : o.1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp ho)).2
  have h2 : o'.1 = x := (Finset.mem_filter.mp (Finset.mem_coe.mp ho')).2
  exact Prod.ext (h1.trans h2.symm) e

/-- **Two distinct points of a uniform permutation share their rate** for at most
`|Z| / (|X × Z| - 1)` of the permutations. -/
theorem avg_perm_rate_le {ι ι' : X × Z} (hne : ι ≠ ι') (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag ((π ι).1 = (π ι').1)) ≤
      (Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹ :=
  avg_perm_fiber_le Prod.fst card_fst_fiber_le hne h2

/-- A label at `q` meets a round entered at `p`: equal rates after `π` (the round's `k'` row) or
equal capacities after `k'` (the round's `h` cell). -/
def Meet (π : Equiv.Perm (X × Z)) (k' : X → Z) (q p : X × Z) : Prop :=
  (π q).1 = (π p).1 ∨ gcap k' (π q) = gcap k' (π p)

theorem flag_le_one (P : Prop) : flag P ≤ 1 := by
  by_cases h : P
  · rw [flag_true h]
  · rw [flag_false h]; exact zero_le

/-- The five rate collisions involving a label point. -/
def RateHit (π : Equiv.Perm (X × Z)) (q₁ q₂ p₁ p₂ : X × Z) : Prop :=
  (π q₁).1 = (π q₂).1 ∨ (π q₁).1 = (π p₁).1 ∨ (π q₁).1 = (π p₂).1 ∨ (π q₂).1 = (π p₁).1 ∨
    (π q₂).1 = (π p₂).1

theorem avg_rateHit_le {q₁ q₂ p₁ p₂ : X × Z} (hq : q₁ ≠ q₂) (h11 : q₁ ≠ p₁) (h12 : q₁ ≠ p₂)
    (h21 : q₂ ≠ p₁) (h22 : q₂ ≠ p₂) (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (RateHit π q₁ q₂ p₁ p₂)) ≤
      5 * ((Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  set β := (Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹
  unfold RateHit
  refine avg_flag_union.trans ?_
  refine (add_le_add (avg_perm_rate_le hq h2) (avg_flag_union.trans (add_le_add
    (avg_perm_rate_le h11 h2) (avg_flag_union.trans (add_le_add (avg_perm_rate_le h12 h2)
      (avg_flag_union.trans (add_le_add (avg_perm_rate_le h21 h2)
        (avg_perm_rate_le h22 h2)))))))).trans_eq ?_
  ring

/-- **Two labels meet two rounds** for at most `|Z|^-2 + 5 |Z| / (|X × Z| - 1)` of `(π, k')`. -/
theorem avg_meet_pair [Nonempty Z] {q₁ q₂ p₁ p₂ : X × Z} (hq : q₁ ≠ q₂) (h11 : q₁ ≠ p₁)
    (h12 : q₁ ≠ p₂) (h21 : q₂ ≠ p₁) (h22 : q₂ ≠ p₂) (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        flag (Meet π k' q₁ p₁ ∧ Meet π k' q₂ p₂)) ≤
      ((Fintype.card Z : ℝ≥0∞) ^ 2)⁻¹ +
        5 * ((Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  have hπ : ∀ π : Equiv.Perm (X × Z), (avg fun k' : X → Z ↦
      flag (Meet π k' q₁ p₁ ∧ Meet π k' q₂ p₂)) ≤
        flag (RateHit π q₁ q₂ p₁ p₂) + ((Fintype.card Z : ℝ≥0∞) ^ 2)⁻¹ := by
    intro π
    by_cases hR : RateHit π q₁ q₂ p₁ p₂
    · rw [flag_true hR]
      exact (avg_le fun k' ↦ flag_le_one _).trans le_self_add
    · rw [flag_false hR, zero_add]
      simp only [RateHit, not_or] at hR
      obtain ⟨n12, n11, n1p2, n21, n22⟩ := hR
      let r : Fin 2 ↪ X := ⟨![(π q₁).1, (π q₂).1], by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
      let a : Fin 2 → X := ![(π p₁).1, (π p₂).1]
      have ha : ∀ j j', a j ≠ r j' := by
        intro j j' e
        change a j = ![(π q₁).1, (π q₂).1] j' at e
        fin_cases j <;> fin_cases j' <;> simp [a] at e <;>
          first | exact n11 e.symm | exact n21 e.symm | exact n1p2 e.symm | exact n22 e.symm
      let d : Fin 2 → Z := ![(π p₁).2 - (π q₁).2, (π p₂).2 - (π q₂).2]
      have h := avg_flag_targets r a ha d
      rw [Fintype.card_fin] at h
      refine le_trans (avg_mono fun k' ↦ flag_mono fun hm j ↦ ?_) h.le
      have solve : ∀ {s t : X × Z}, (π s).1 ≠ (π t).1 → Meet π k' s t →
          k' (π s).1 = k' (π t).1 + ((π t).2 - (π s).2) := by
        intro s t hne hmeet
        rcases hmeet with e | e
        · exact absurd e hne
        · unfold gcap at e
          calc k' (π s).1 = ((π s).2 + k' (π s).1) - (π s).2 := by abel
            _ = ((π t).2 + k' (π t).1) - (π s).2 := by rw [e]
            _ = _ := by abel
      fin_cases j
      · exact solve n11 hm.1
      · exact solve n22 hm.2
  calc _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦
        flag (RateHit π q₁ q₂ p₁ p₂) + ((Fintype.card Z : ℝ≥0∞) ^ 2)⁻¹) := avg_mono hπ
    _ = _ := by
        rw [avg_add, avg_const, add_comm]
    _ ≤ _ := add_le_add le_rfl (avg_rateHit_le hq h11 h12 h21 h22 h2)

variable (X Z) in
/-- The cost of two labels meeting two given rounds: `|Z|^-2 + 5 |Z| / (|X × Z| - 1)`. -/
noncomputable def meetCost : ℝ≥0∞ :=
  ((Fintype.card Z : ℝ≥0∞) ^ 2)⁻¹ +
    5 * ((Fintype.card Z : ℝ≥0∞) * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)

/-- **Two labels meet some rounds**: a union over the ordered pairs of rounds `ι`, at round
points `p` apart from both label points. -/
theorem avg_meet_union [Nonempty Z] {ι : Type} [Fintype ι] (p : ι → X × Z) {q₁ q₂ : X × Z}
    (hq : q₁ ≠ q₂) (hp₁ : ∀ i, q₁ ≠ p i) (hp₂ : ∀ i, q₂ ≠ p i) (h2 : 2 ≤ Fintype.card (X × Z)) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
        flag (∃ ii : ι × ι, Meet π k' q₁ (p ii.1) ∧ Meet π k' q₂ (p ii.2))) ≤
      (Fintype.card ι : ℝ≥0∞) ^ 2 * meetCost X Z := by
  calc _ ≤ avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
          ∑ ii : ι × ι, flag (Meet π k' q₁ (p ii.1) ∧ Meet π k' q₂ (p ii.2))) :=
        avg_mono fun π ↦ avg_mono fun k' ↦ flag_exists_le_sum _
    _ = ∑ ii : ι × ι, avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦
          flag (Meet π k' q₁ (p ii.1) ∧ Meet π k' q₂ (p ii.2))) := by
        rw [← avg_finset_sum]
        exact avg_congr fun π ↦ avg_finset_sum _ _
    _ ≤ ∑ _ii : ι × ι, meetCost X Z :=
        sum_le_sum fun ii _ ↦ avg_meet_pair hq (hp₁ ii.1) (hp₁ ii.2) (hp₂ ii.1) (hp₂ ii.2) h2
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]

end generic

end leanSphincs.QuantumGame.Qrpm.Load

end
