module

public import Proof.Scheme.Code
public import Proof.Scheme.Search

@[expose] public section

/-!
# The acceptance rate of the WOTS+C code: `α ≥ 1/2018`

`α = [z^375](1 + … + z^15)^40 / 2^160`, the share of `160`-bit digit strings with digit sum `375`.
The certificate (`two_pow_le_codeCount_mul`) reads the coefficient off one power of `2^193` (the
existing `codeCount_target`), so the kernel checks one multiplication of big numbers. Against the real
encoding of `256`-bit outputs (`TargetSum.decodeOutput`), at least `2^256 / 2018` outputs decode
(`two_pow_le_card_accepting_mul`), at most `2017 · 2^256 / 2018` are rejected
(`card_rejecting_mul_le`), and one trial rejects with probability at most `2017/2018`
(`failMass_decode_le`). The estimates downstream use the uniform rate `2047/2048 ≥ 2017/2018`
(`failMass_decode_le_uniform`), which also covers the rate after exposures.
-/

open Finset ENNReal

set_option maxRecDepth 100000

namespace leanSphincs.Quantum.Selection

variable [Params]

open Completeness TargetSum

/-- The acceptance rate of the target-sum code on `160`-bit strings. -/
noncomputable def alpha : ℝ := (codeCount targetSum : ℝ) / 2 ^ (numChains * winternitzBits)

set_option exponentiation.threshold 1024 in
/-- The code count certificate: at least one codeword in `2018` strings. -/
theorem two_pow_le_codeCount_mul :
    2 ^ (numChains * winternitzBits) ≤ 2018 * codeCount targetSum := by
  rw [codeCount_target, Nat.geomSum_eq (by decide)]
  rw [winternitzBits_eq, chainLength_eq, numChains_eq, targetSum_eq]
  decide

theorem alpha_ge : (1 / 2018 : ℝ) ≤ alpha := by
  have h : (2 : ℝ) ^ (numChains * winternitzBits) ≤ 2018 * codeCount targetSum := by
    exact_mod_cast two_pow_le_codeCount_mul
  rw [alpha, le_div_iff₀ (by positivity)]
  linarith

/-- The accepted outputs. -/
def accepting : Finset HashOutput := univ.filter fun u => (decodeOutput u).isSome

/-- The rejected outputs. -/
def rejecting : Finset HashOutput := univ.filter fun u => decodeOutput u = none

/-- Every codeword, followed by every value of the remaining `96` bits, decodes. -/
theorem codeCount_mul_le_card_accepting :
    codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) ≤ accepting.card := by
  have hS : ((univ.filter fun x : Encoding => TargetSum.sum x = targetSum) ×ˢ
      (univ : Finset (Fin (2 ^ (256 - numChains * winternitzBits))))).card =
      codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) := by
    rw [card_product, card_univ, Fintype.card_fin]
    rfl
  rw [← hS]
  apply card_le_card_of_injOn (fun p => outputOf p.1 p.2.val)
  · intro p hp
    have hvalid : Valid p.1 := (mem_filter.mp (mem_product.mp hp).1).2
    simp [accepting, decodeOutput_outputOf p.1 hvalid p.2.isLt]
  · intro p _ q _ heq
    have heq' : outputOf p.1 p.2.val = outputOf q.1 q.2.val := heq
    have e1 := congrArg outputEncoding heq'
    rw [outputEncoding_outputOf _ p.2.isLt, outputEncoding_outputOf _ q.2.isLt] at e1
    have e2 := congrArg outputValue heq'
    rw [outputValue_outputOf _ p.2.isLt, outputValue_outputOf _ q.2.isLt, e1] at e2
    exact Prod.ext e1 (Fin.ext (Nat.add_left_cancel e2))

theorem card_hashOutput : Fintype.card HashOutput = 2 ^ 256 := Fintype.card_bitVec 256

/-- At least one output in `2018` decodes. -/
theorem two_pow_le_card_accepting_mul : 2 ^ 256 ≤ 2018 * accepting.card := by
  have hle := numChains_mul_winternitzBits_le
  calc 2 ^ 256 = 2 ^ (numChains * winternitzBits) * 2 ^ (256 - numChains * winternitzBits) := by
        rw [← pow_add, Nat.add_sub_cancel' (hle.trans (by decide))]
    _ ≤ 2018 * codeCount targetSum * 2 ^ (256 - numChains * winternitzBits) :=
        Nat.mul_le_mul_right _ two_pow_le_codeCount_mul
    _ ≤ 2018 * accepting.card := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ codeCount_mul_le_card_accepting

theorem card_accepting_add_rejecting : accepting.card + rejecting.card = 2 ^ 256 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset HashOutput))
    (p := fun u : HashOutput => (decodeOutput u).isSome)
  simp only [Option.not_isSome_iff_eq_none] at h
  rw [card_univ, card_hashOutput] at h
  exact h

/-- At most `2017` outputs in `2018` are rejected. -/
theorem card_rejecting_mul_le : 2018 * rejecting.card ≤ 2017 * 2 ^ 256 := by
  have h1 := two_pow_le_card_accepting_mul
  have h2 := card_accepting_add_rejecting
  omega

/-- One fresh trial rejects with probability at most `2017/2018`. -/
theorem failMass_decode_le : failMass decodeOutput ≤ 2017 / 2018 := by
  have h := card_rejecting_mul_le
  rw [failMass, card_hashOutput]
  have hrej : (univ.filter fun u : HashOutput => decodeOutput u = none) = rejecting := rfl
  rw [hrej, ENNReal.div_le_iff (by positivity) (by simp), mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  rw [mul_comm]
  exact_mod_cast (show 2018 * rejecting.card ≤ 2 ^ 256 * 2017 by omega)

/-- The uniform rate: one fresh trial rejects with probability at most `2047/2048`. -/
theorem failMass_decode_le_uniform : failMass decodeOutput ≤ 2047 / 2048 := by
  have h := card_rejecting_mul_le
  rw [failMass, card_hashOutput]
  have hrej : (univ.filter fun u : HashOutput => decodeOutput u = none) = rejecting := rfl
  rw [hrej, ENNReal.div_le_iff (by positivity) (by simp), mul_comm, ← mul_div_assoc,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  rw [mul_comm]
  exact_mod_cast (show 2048 * rejecting.card ≤ 2 ^ 256 * 2047 by omega)
