module

public import Proof.Qrpm.Assembly.Masked
public import Proof.Qrpm.Assembly.PathsBad

@[expose] public section

/-!
# Structural counts and the mask's cost

* `position_count_tight`: at most `V₀ < 2^61` structural positions; `round_count_tight`: at most
  `7 V₀ < 2^64` rounds (seven per WOTS+C key, at most seven per position); `round_count`: the
  weaker `2^76` of the interfaces that allow it.
* `mask_cost`: the structural mask fails with probability at most `2^-358` for both profiles.
-/

namespace leanSphincs.QuantumGame.Qrpm.Load

open Spec Private QuantumBridge StaticWave Security Paths Finset
open scoped ENNReal

private theorem union_image {D I : Type} [DecidableEq D] [Fintype I] (s : Finset D) (f : I → D) :
    #(s ∪ univ.image f) ≤ #s + Fintype.card I :=
  (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_image_le.trans (le_of_eq card_univ)))

private theorem position_count [Params] :
    Fintype.card Position ≤
      numLayers * (2 ^ totalHeight * (2 ^ maxLayerHeight * (numChains * (chainLength - 1)))) +
      numLayers * (2 ^ totalHeight * 2 ^ maxLayerHeight) +
      numLayers * (2 ^ totalHeight * (maxLayerHeight * 2 ^ maxLayerHeight)) +
      2 ^ totalHeight * (forsTrees * 2 ^ forsHeight) +
      2 ^ totalHeight * (forsTrees * (forsHeight * 2 ^ forsHeight)) + 2 ^ totalHeight := by
  have hσ : Fintype.card (Σ z : FLevel, Fin (2 ^ (forsHeight - (z.val + 1)))) ≤
      forsHeight * 2 ^ forsHeight := by
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (2 ^ forsHeight) fun i _ ↦ ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    · simp [FLevel]
  have h₀ {D I : Type} [DecidableEq D] [Fintype I] (f : I → D) :
      #(univ.image f) ≤ Fintype.card I := card_image_le.trans (le_of_eq card_univ)
  refine (union_image _ _).trans ?_
  refine (Nat.add_le_add (union_image _ _) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (union_image _ _) le_rfl) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (union_image _ _) le_rfl) le_rfl) le_rfl).trans ?_
  have last {D A B : Type} [Fintype A] [Fintype B] [DecidableEq D] (f : A → D) (g : B → D) :
      #(univ.image f ∪ univ.image g) ≤ Fintype.card A + Fintype.card B :=
    (union_image _ g).trans (Nat.add_le_add (h₀ _) le_rfl)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (last _ _) le_rfl)
    le_rfl) le_rfl) le_rfl).trans ?_
  simp only [Fintype.card_prod, Layer, TreeIndex, ChainStep, ChainIndex, LeafIndex, Index,
    FTree, FLeaf, Fintype.card_fin]
  gcongr

/-- **At most `V₀ = 3·2^50·(600 + 1 + 20) + 2^30·(17·1024·11 + 1) < 2^61` structural positions**
in both profiles: chain steps, WOTS+C keys and tree nodes of the three layers, FORS leaves and
nodes, and the FORS roots. -/
theorem position_count_tight (p : Profile) : Fintype.card (@Position p.params) ≤ 2 ^ 61 := by
  let _ := p.params
  refine position_count.trans ?_
  cases p <;> decide

/-- **At most `7 V₀ < 2^64` structural rounds**: at most seven per position. -/
theorem round_count_tight (p : Profile) : Fintype.card (@Round p.params) ≤ 2 ^ 64 := by
  let _ := p.params
  refine (Fintype.card_le_of_injective (fun r : Round ↦ r.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_right 7 position_count).trans ?_
  cases p <;> decide

/-- The weaker round count `2^76` of the interfaces that allow it. -/
theorem round_count (p : Profile) : Fintype.card (@Round p.params) ≤ 2 ^ 76 :=
  (round_count_tight p).trans (Nat.pow_le_pow_right (by decide) (by decide))

theorem mask_cost (p : Profile) (M : @Mat p.params) :
    @maskBad p.params M ≤ ((2 : ℝ≥0∞)^358)⁻¹ := by
  let _ := p.params
  have hr : (Fintype.card Round : ℝ≥0∞) ≤ 2 ^ 76 := by exact_mod_cast round_count p
  have hcard : 2 ≤ Fintype.card (X × Z) := by
    rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 1088 + 512)
  refine (maskBad_le M hcard).trans ?_
  rw [Fintype.card_prod, card_rate, card_capacity]
  have hc : (2 : ℝ≥0∞) ^ 1599 ≤ ((2 ^ 1088 * 2 ^ 512 - 1 : ℕ) : ℝ≥0∞) := by
    have hs (n : ℕ) : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
      rw [pow_succ]
      have : 0 < 2 ^ n := Nat.two_pow_pos _
      omega
    have cast (n : ℕ) : (2 : ℝ≥0∞) ^ n ≤ ((2 ^ (n+1) - 1 : ℕ) : ℝ≥0∞) := by
      have h := (Nat.cast_le (α := ℝ≥0∞)).mpr (hs n)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h
      exact h
    rw [← pow_add, show 1088 + 512 = 1599 + 1 from rfl]
    exact cast 1599
  rw [Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (b := (2 ^ 76 : ℝ≥0∞) ^ 2 * (2 ^ 1088)⁻¹ +
    (2 ^ 76) ^ 2 * (2 ^ 1088 * (2 ^ 1599)⁻¹)) ?_ ?_
  · gcongr
  rw [← pow_mul, show (2 : ℝ≥0∞) ^ 1088 * (2 ^ 1599)⁻¹ = (2 ^ 511)⁻¹ from
    two_pow_mul_inv 1088 511,
    show (2 : ℝ≥0∞) ^ (76 * 2) * (2 ^ 1088)⁻¹ = (2 ^ 936)⁻¹ from two_pow_mul_inv 152 936,
    show (2 : ℝ≥0∞) ^ (76 * 2) * (2 ^ 511)⁻¹ = (2 ^ 359)⁻¹ from two_pow_mul_inv 152 359]
  refine le_trans (add_le_add (show ((2 : ℝ≥0∞) ^ 936)⁻¹ ≤ (2 ^ 359)⁻¹ by
    gcongr <;> norm_num) le_rfl) ?_
  rw [← two_mul]
  simpa only [pow_one] using (two_pow_mul_inv 1 358).le

end leanSphincs.QuantumGame.Qrpm.Load
