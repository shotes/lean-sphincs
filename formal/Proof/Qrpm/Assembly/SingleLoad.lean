module

public import Proof.Qrpm.Assembly.Single
public import Proof.Qrpm.Assembly.MaskCost
public import Proof.Qrpm.Assembly.PathsBlocks

@[expose] public section

/-!
# The single masks are injective but for a negligible set of permutations

The first block of the one-block tweakable input `A ‖ ADRS(s) ‖ d` (62 bytes) determines both the
position `s` (`tweak_head_inj`, `Position.fields_injective`) and the digest `d` (the whole input;
`bytesLE_injective`), so `block A` is injective (`block_injective`). Hence the entering points
`(block A l, k (block A l))` are distinct, and for a uniform permutation the masked rates or the
masked capacities collide with probability at most `|Single|² (|Z| + |X|) / (|X × Z| - 1)`, with
`|Single| ≤ 2^61 · 2^160` (`Load.position_count_tight`; `unique_bad`: `2^-68`). The estimate holds
for every public parameter and every key; it reads neither the private table nor the structural rounds.
-/

namespace leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint

open Paths Core GraphLabels Load Spec Private Stopped StaticWave QuantumBridge Security Security.Graph
  Concrete _root_.Quantum _root_.Quantum.Sponge
open scoped ENNReal Classical

section block

variable [Params]

theorem length_single_input (A : PublicParameter) (l : Single) :
    (tweakableHashInput A l.1.domain (bytesLE hashBytes l.2)).length = 62 := by
  rw [length_tweak, (bytesLE_length hashBytes l.2).trans hashBytes_eq]

theorem head_block (A : PublicParameter) (l : Single) :
    (blocks (tweakableHashInput A l.1.domain (bytesLE hashBytes l.2))).head? =
      some (block A l) := by
  unfold block
  have hl := length_blocks (tweakableHashInput A l.1.domain (bytesLE hashBytes l.2))
  cases h : blocks (tweakableHashInput A l.1.domain (bytesLE hashBytes l.2)) with
  | nil => rw [h] at hl; simp at hl
  | cons a t => rfl

/-- **The first blocks of the single inputs are distinct.** -/
theorem block_injective (A : PublicParameter) : Function.Injective (block A) := by
  intro l l' h
  have hh := (head_block A l).trans ((congrArg some h).trans (head_block A l').symm)
  have hs : l.1 = l'.1 := Security.Position.fields_injective (tweak_head_inj hh).1
  have t := Quantum.Layout.take_eq_of_firstBlock_eq (k := 62) (by norm_num)
    (length_single_input A l).ge (length_single_input A l').ge (firstBlock_eq_of_head hh)
  rw [List.take_of_length_le (length_single_input A l).le,
    List.take_of_length_le (length_single_input A l').le] at t
  exact Prod.ext hs (_root_.leanSphincs.bytesLE_injective (n := hashBytes)
    (tweakableInput_injective t).2.2)

end block

theorem card_single (p : Profile) : (@Fintype.card (@Single p.params) _ : ℝ≥0∞) ≤ 2 ^ 221 := by
  let _ := p.params
  have hp : Fintype.card Position ≤ 2 ^ 61 := position_count_tight p
  have hd : Fintype.card Digest = 2 ^ 160 := by rw [Fintype.card_bitVec, digestBits_eq]
  have hn : Fintype.card Single ≤ 2 ^ 221 := by
    rw [Fintype.card_prod, hd, show (2 : ℕ) ^ 221 = 2 ^ 61 * 2 ^ 160 by norm_num]
    exact Nat.mul_le_mul_right _ hp
  exact_mod_cast hn

theorem card_perm_den : (2 : ℝ≥0∞) ^ 1599 ≤ ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞) := by
  rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
  have hs (n : ℕ) : 2 ^ n ≤ 2 ^ (n + 1) - 1 := by
    rw [pow_succ]
    have : 0 < 2 ^ n := Nat.two_pow_pos _
    omega
  rw [show 1088 + 512 = 1599 + 1 from rfl]
  have h := (Nat.cast_le (α := ℝ≥0∞)).mpr (hs 1599)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-- **The single masks are injective** for all but `2^-68` of the permutations, for every public
parameter and every key. -/
theorem unique_bad (p : Profile) (A : @PublicParameter p.params) (f : JointKey) :
    avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬@Unique p.params A π f)) ≤ ((2 : ℝ≥0∞)^68)⁻¹ := by
  let _ := p.params
  have hι : Function.Injective fun l : Single ↦ (block A l, (keys f).1 (block A l)) :=
    fun l l' h ↦ block_injective A (congrArg Prod.fst h)
  have h2 : 2 ≤ Fintype.card (X × Z) := by
    rw [Fintype.card_prod, card_rate, card_capacity, ← pow_add]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 1 ≤ 1088 + 512)
  have hS := card_single p
  have hD := card_perm_den
  have hr : avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective ((masks A π).rateX f))) ≤
      ((2 : ℝ≥0∞) ^ 69)⁻¹ := by
    refine (avg_not_injective_le (fun π l ↦ (masks A π).rateX f l)
      fun a b hab ↦ avg_perm_rate_le (hι.ne hab) h2).trans ?_
    rw [card_capacity, Nat.cast_pow, Nat.cast_ofNat]
    calc (Fintype.card Single : ℝ≥0∞) ^ 2 *
          ((2 : ℝ≥0∞) ^ 512 * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
        ≤ (2 ^ 221) ^ 2 * (2 ^ 512 * (2 ^ 1599)⁻¹) := by gcongr
      _ = (2 ^ 645)⁻¹ := by
        rw [← pow_mul, show (2 : ℝ≥0∞) ^ 512 * (2 ^ 1599)⁻¹ = (2 ^ 1087)⁻¹ from
          two_pow_mul_inv 512 1087, show (2 : ℝ≥0∞) ^ (221 * 2) * (2 ^ 1087)⁻¹ = (2 ^ 645)⁻¹ from
          two_pow_mul_inv 442 645]
      _ ≤ (2 ^ 69)⁻¹ := by gcongr <;> norm_num
  have hc : avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective ((masks A π).capZ f))) ≤
      ((2 : ℝ≥0∞) ^ 69)⁻¹ := by
    refine (avg_not_injective_le (fun π l ↦ (masks A π).capZ f l)
      fun a b hab ↦ avg_perm_gcap_le (keys f).2 (hι.ne hab) h2).trans ?_
    rw [card_rate, Nat.cast_pow, Nat.cast_ofNat]
    calc (Fintype.card Single : ℝ≥0∞) ^ 2 *
          ((2 : ℝ≥0∞) ^ 1088 * ((Fintype.card (X × Z) - 1 : ℕ) : ℝ≥0∞)⁻¹)
        ≤ (2 ^ 221) ^ 2 * (2 ^ 1088 * (2 ^ 1599)⁻¹) := by gcongr
      _ = (2 ^ 69)⁻¹ := by
        rw [← pow_mul, show (2 : ℝ≥0∞) ^ 1088 * (2 ^ 1599)⁻¹ = (2 ^ 511)⁻¹ from
          two_pow_mul_inv 1088 511, show (2 : ℝ≥0∞) ^ (221 * 2) * (2 ^ 511)⁻¹ = (2 ^ 69)⁻¹ from
          two_pow_mul_inv 442 69]
  have hor (π : Equiv.Perm (X × Z)) : flag (¬Unique A π f) ≤
      flag (¬Function.Injective ((masks A π).rateX f)) +
        flag (¬Function.Injective ((masks A π).capZ f)) := by
    by_cases ha : Function.Injective ((masks A π).rateX f)
    · by_cases hb : Function.Injective ((masks A π).capZ f)
      · rw [flag_false (not_not.mpr ⟨ha, hb⟩)]
        exact zero_le
      · rw [flag_true hb, flag_true fun hu : Unique A π f ↦ hb hu.2]
        exact le_add_self
    · rw [flag_true ha, flag_true fun hu : Unique A π f ↦ ha hu.1]
      exact le_self_add
  calc avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Unique A π f))
      ≤ avg (fun π : Equiv.Perm (X × Z) ↦ flag (¬Function.Injective ((masks A π).rateX f)) +
          flag (¬Function.Injective ((masks A π).capZ f))) := avg_mono hor
    _ = _ := avg_add _ _
    _ ≤ ((2 : ℝ≥0∞) ^ 69)⁻¹ + ((2 : ℝ≥0∞) ^ 69)⁻¹ := add_le_add hr hc
    _ = ((2 : ℝ≥0∞) ^ 68)⁻¹ := by
        rw [← two_mul]
        simpa only [pow_one] using two_pow_mul_inv 1 68

end leanSphincs.QuantumGame.Qrpm.GraphRuntime.Staged.Joint
