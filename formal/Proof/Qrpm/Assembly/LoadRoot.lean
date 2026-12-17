module

public import Proof.Qrpm.Assembly.LoadKeccak

@[expose] public section

/-!
# Roots as bases, and unordered load witnesses

* `rootOfBase`, `card_base`: the `2^160` roots of `N = 20` bytes, indexed by bases (big-endian).
  Only unions that stay below one may range over all roots: `HwLoad2` (`EligibleLoad`) and the
  self-aliases (`LoadSelf.avg_not_selfLoad36_rootOf_le`). The load `HStatic18` is bounded only at
  a root fixed beside `(π, k')` (`LoadKeccak`); at the actual root of the sampled key it is
  `LoadConcrete.irregular_le`, through the root `rootBytes p y` of the structural outputs.
* `exists_of_not_capLoad'`, `avg_not_capLoad_iid'`, `avg_not_capLoad_le'`, `avg_not_static_le'`:
  generic unordered witnesses, `C(|L|, m + 1) / |Z|^m` instead of `|L|^(m+1) / |Z|^m`.
-/

open Finset
open scoped ENNReal

namespace leanSphincs.QuantumGame.Qrpm.Load

open Model Spec Private QuantumBridge Keccak

/-! ## Unordered witnesses of an overloaded cell -/

section load

variable {L Z : Type} [Fintype L] [DecidableEq L] [Fintype Z] [DecidableEq Z]

/-- **`m + 1` labels at one cell**, unordered: off `CapLoad m`, an `(m + 1)`-set of labels on which
the cell is constant. -/
theorem exists_of_not_capLoad' {m : ℕ} {c : L → Z} (h : ¬CapLoad m c) :
    ∃ T ∈ (univ : Finset L).powersetCard (m + 1), ∃ z, ∀ b ∈ T, c b = z := by
  unfold CapLoad at h
  push Not at h
  obtain ⟨z, hz⟩ := h
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hz)
  exact ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hTc⟩, z, fun b hb ↦ (mem_filter.mp (hT hb)).2⟩

/-- **More than `m` iid uniform values share a cell** for at most `C(|L|, m + 1) / |Z|^m`. -/
theorem avg_not_capLoad_iid' [Nonempty Z] (m : ℕ) :
    avg (fun u : L → Z ↦ flag (¬CapLoad m u)) ≤
      ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  let S : Finset (Finset L) := (univ : Finset L).powersetCard (m + 1)
  have hp (T : Finset L) : avg (fun u : L → Z ↦ flag (T ∈ S ∧ ∃ z, ∀ b ∈ T, u b = z)) ≤
      ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hT : T ∈ S
    · have hc : T.card = m + 1 := (mem_powersetCard.mp hT).2
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
      have hJ : (T.erase a).card = m := by rw [card_erase_of_mem ha, hc, Nat.add_sub_cancel]
      rw [← hJ, ← avg_flag_eq_on (notMem_erase a T)]
      refine avg_mono fun u ↦ flag_mono fun h b hb ↦ ?_
      obtain ⟨z, hz⟩ := h.2
      rw [hz b (mem_of_mem_erase hb), hz a ha]
    · exact avg_le fun u ↦ by rw [flag_false fun h ↦ hT h.1]; exact zero_le
  have h := avg_flag_list S.toList _ hp
  refine le_trans (avg_mono fun u ↦ flag_mono fun hu ↦ ?_) (h.trans_eq ?_)
  · obtain ⟨T, hT, z, hz⟩ := exists_of_not_capLoad' hu
    exact ⟨T, mem_toList.mpr hT, hT, z, hz⟩
  · rw [length_toList, card_powersetCard, card_univ]

end load

section bounds

variable {L X Z : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X] [Fintype Z]
  [DecidableEq Z] [AddCommGroup Z]

/-- **Loads, unordered**: at distinct rates, more than `m` labels share an `h`-cell for at most
`C(|L|, m + 1) / |Z|^m` of `k'`. -/
theorem avg_not_capLoad_le' (q : L → X × Z) {k : X → Z} {π : Equiv.Perm (X × Z)}
    (hR : RateInj k π q) (m : ℕ) :
    avg (fun k' : X → Z ↦ flag (¬CapLoad m fun a ↦ capCell k k' π (q a))) ≤
      ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have h1 := avg_restrict ⟨fun a ↦ rateOut k π (q a), hR⟩ (fun v : L → Z ↦
    flag (¬CapLoad m fun a ↦ (π ((q a).1, (q a).2 + k (q a).1)).2 + v a))
  have h2 := avg_equiv (Equiv.piCongrRight fun a ↦
    Equiv.addLeft (π ((q a).1, (q a).2 + k (q a).1)).2) (fun u : L → Z ↦ flag (¬CapLoad m u))
  exact h1.trans_le (h2.trans_le (avg_not_capLoad_iid' m))

/-- **The static fraction, unordered loads**, over `(π, k')` for every `k`. -/
theorem avg_not_static_le' (q : L → X × Z) (hq : Function.Injective q) (k : X → Z) (m : ℕ) :
    avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      (Fintype.card L : ℝ≥0∞) ^ 2 * (Fintype.card X : ℝ≥0∞)⁻¹ +
        ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
  have hpt (π : Equiv.Perm (X × Z)) : avg (fun k' : X → Z ↦ flag (¬Static m k k' π q)) ≤
      flag (¬RateInj k π q) +
        ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹ := by
    by_cases hR : RateInj k π q
    · rw [flag_false (not_not_intro hR), zero_add]
      exact (avg_mono fun k' ↦ flag_mono fun h h' ↦ h ⟨hR, h'⟩).trans (avg_not_capLoad_le' q hR m)
    · rw [flag_true hR]
      exact (avg_le fun k' ↦ flag_le_one _).trans le_self_add
  calc avg (fun π : Equiv.Perm (X × Z) ↦ avg fun k' : X → Z ↦ flag (¬Static m k k' π q))
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬RateInj k π q) +
          ((Fintype.card L).choose (m + 1) : ℝ≥0∞) * ((Fintype.card Z : ℝ≥0∞) ^ m)⁻¹) :=
        avg_mono hpt
    _ = _ := by rw [avg_add, avg_const]
    _ ≤ _ := add_le_add_left (avg_not_rateInj_le q hq k) _

end bounds

/-! ## Roots -/

/-- The 20-byte roots, indexed by bases (big-endian). -/
def rootOfBase (b : Stopped.Base) : Bytes := (Stopped.base.symm b).toList

theorem card_base : (Fintype.card Stopped.Base : ℝ≥0∞) = 2 ^ 160 := by
  rw [Fintype.card_bitVec, Nat.cast_pow, Nat.cast_ofNat]

end leanSphincs.QuantumGame.Qrpm.Load

end
