module

public import Proof.Qrom.Tables

@[expose] public section

/-! # Coordinates and collisions of a uniform product

A uniform family `S : ι → Y` has uniform coordinates (`avg_coord`). The event that some
coordinate lies in a set of density `δ` has density at most `|ι| δ` (`avg_flag_exists_coord`),
with no independence between the coordinates' events. Two distinct coordinates agree with
probability `1 / |Y|` (`avg_flag_coord_eq`), so a family over `Fin n` fails to be injective with
probability at most `C(n, 2) / |Y|` (`avg_not_injective`), by a union over unordered pairs. For
seeds this is `C(n, 2) / 2^256` (`avg_seeds_not_injective`), for the 20-byte public fields
`C(n, 2) · 2^-160` (`avg_words_not_injective`). -/

namespace leanSphincs.QuantumGame.Multi.Qrom

open Spec Private QuantumGame.Qrom
open scoped ENNReal

/-- A union of events is flagged by the sum of their flags. -/
theorem flag_exists_le {T : Type} (s : Finset T) (E : T → Prop) :
    flag (∃ t ∈ s, E t) ≤ ∑ t ∈ s, flag (E t) := by
  by_cases h : ∃ t ∈ s, E t
  · obtain ⟨t, ht, he⟩ := h
    rw [flag_true ⟨t, ht, he⟩, ← flag_true he]
    exact Finset.single_le_sum (f := fun t ↦ flag (E t)) (fun _ _ ↦ zero_le) ht
  · rw [flag_false h]
    exact zero_le

theorem flag_exists_le_univ {T : Type} [Fintype T] (E : T → Prop) :
    flag (∃ t, E t) ≤ ∑ t, flag (E t) :=
  (flag_mono fun ⟨t, he⟩ ↦ ⟨t, Finset.mem_univ t, he⟩).trans (flag_exists_le _ E)

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y]

theorem avg_sum_fin {Θ T : Type} [Fintype Θ] (s : Finset T) (f : T → Θ → ℝ≥0∞) :
    avg (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, avg (f j) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

/-- **One coordinate of a uniform product is uniform.** -/
theorem avg_coord [Nonempty Y] (u : ι) (f : Y → ℝ≥0∞) :
    avg (fun S : ι → Y ↦ f (S u)) = avg f := by
  rw [← avg_equiv (Equiv.funSplitAt u Y).symm, avg_prod]
  refine avg_congr fun y ↦ ?_
  simp only [Equiv.funSplitAt, Equiv.piSplitAt_symm_apply, dite_true]
  exact avg_const (f y)

/-- Some coordinate in a set of density `δ`: density at most `|ι| δ`. -/
theorem avg_flag_exists_coord [Nonempty Y] (E : ι → Y → Prop) {δ : ℝ≥0∞}
    (hE : ∀ u, avg (fun y ↦ flag (E u y)) ≤ δ) :
    avg (fun S : ι → Y ↦ flag (∃ u, E u (S u))) ≤ Fintype.card ι * δ := by
  refine (avg_mono fun S : ι → Y ↦ flag_exists_le_univ fun u ↦ E u (S u)).trans ?_
  rw [avg_sum_fin Finset.univ fun u (S : ι → Y) ↦ flag (E u (S u))]
  refine (Finset.sum_le_sum fun u _ ↦ (avg_coord u (fun y ↦ flag (E u y))).trans_le (hE u)).trans_eq
    ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Some coordinate equal to a fixed value: density at most `|ι| / |Y|`. -/
theorem avg_flag_exists_coord_eq [Nonempty Y] (y₀ : Y) :
    avg (fun S : ι → Y ↦ flag (∃ u, S u = y₀)) ≤ Fintype.card ι * (Fintype.card Y : ℝ≥0∞)⁻¹ :=
  avg_flag_exists_coord (fun _ y ↦ y = y₀) fun _ ↦
    avg_flag_le_inv_card _ fun _ _ h h' ↦ h.trans h'.symm

/-- Two distinct coordinates agree with probability `1 / |Y|`. -/
theorem avg_flag_coord_eq [Nonempty Y] {u u' : ι} (h : u ≠ u') :
    avg (fun S : ι → Y ↦ flag (S u = S u')) ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [← avg_equiv (Equiv.funSplitAt u Y).symm, avg_prod]
  refine avg_le fun y ↦ ?_
  have e : ∀ r : {j // j ≠ u} → Y,
      ((Equiv.funSplitAt u Y).symm (y, r) u = (Equiv.funSplitAt u Y).symm (y, r) u') =
        (r ⟨u', h.symm⟩ = y) := by
    intro r
    simp only [Equiv.funSplitAt, Equiv.piSplitAt_symm_apply, dite_true, h.symm, dite_false]
    exact propext eq_comm
  simp only [e]
  rw [avg_coord (ι := {j // j ≠ u}) ⟨u', h.symm⟩ (fun y' ↦ flag (y' = y))]
  exact avg_flag_le_inv_card _ fun _ _ h h' ↦ h.trans h'.symm

/-- **Collisions of independent coordinates**: a non-injective family has a colliding unordered
pair, each of probability `1 / |Y|`. -/
theorem avg_not_injective [Nonempty Y] (n : ℕ) :
    avg (fun S : Fin n → Y ↦ flag (¬Function.Injective S)) ≤
      n.choose 2 * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  let E : Finset (Fin n) → (Fin n → Y) → Prop := fun t S ↦ ∀ u ∈ t, ∀ u' ∈ t, S u = S u'
  have hcover (S : Fin n → Y) : ¬Function.Injective S →
      ∃ t ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)), E t S := by
    intro hS
    simp only [Function.Injective, not_forall] at hS
    obtain ⟨u, u', he, hne⟩ := hS
    refine ⟨{u, u'}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_pair hne⟩, ?_⟩
    simp only [E, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl)
    exacts [rfl, he, he.symm, rfl]
  have hpair (t : Finset (Fin n)) (ht : t ∈ Finset.powersetCard 2 Finset.univ) :
      avg (fun S ↦ flag (E t S)) ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    obtain ⟨u, u', hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    refine (avg_mono fun S ↦ flag_mono fun hS ↦ ?_).trans (avg_flag_coord_eq hne)
    exact hS u (by simp) u' (by simp)
  refine (avg_mono fun S ↦ (flag_mono (hcover S)).trans (flag_exists_le _ fun t ↦ E t S)).trans ?_
  rw [avg_sum_fin _ fun t S ↦ flag (E t S)]
  refine (Finset.sum_le_sum hpair).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Repeated secret seeds: probability at most `C(n, 2) / 2^256`. -/
theorem avg_seeds_not_injective (n : ℕ) :
    avg (fun S : Fin n → Seed ↦ flag (¬Function.Injective S)) ≤
      n.choose 2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [← card_seed]
  exact avg_not_injective n

theorem card_word : (Fintype.card Word : ℝ≥0∞) = 2 ^ 160 := by
  rw [_root_.leanSphincs.Quantum.Windows.card_vector_uInt8, Nat.cast_pow,
    show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- Repeated public fields: probability at most `C(n, 2) · 2^-160`. -/
theorem avg_words_not_injective (n : ℕ) :
    avg (fun A : Fin n → Word ↦ flag (¬Function.Injective A)) ≤
      n.choose 2 * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [← card_word]
  exact avg_not_injective n

end leanSphincs.QuantumGame.Multi.Qrom
