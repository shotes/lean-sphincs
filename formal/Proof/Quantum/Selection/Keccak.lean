module

public import Proof.Quantum.Sponge.Typed
public import Proof.Quantum.Selection.Qrpm

@[expose] public section

open OracleComp OracleSpec Finset
open scoped ENNReal

namespace leanSphincs.Quantum.Selection

open Model Security QuantumBridge Sampling

variable [Params]

theorem keccak_trial (σ : Equiv.Perm KeccakState) (x : HashInput) (_ : Short.IsShort x)
    (hx : x.length = encLength) : Spec.keccakOf σ x = readState (σ (absorbOne x)) :=
  keccakOf_oneBlock σ (by rw [hx, encLength_eq]; decide)

theorem keccak_trial_inj (x y : HashInput) (_ : Short.IsShort x) (_ : Short.IsShort y)
    (hx : x.length = encLength) (hy : y.length = encLength) :
    absorbOne x = absorbOne y → x = y :=
  absorbOne_inj (by rw [hx, encLength_eq]; decide) (by rw [hy, encLength_eq]; decide)

/-- A static bound without any independence assumption on the signed node. The public
parameter is fixed before sampling the permutation. All candidate node digests are charged. -/
theorem prob_not_wotsGood_keccak [ShakeTable] (parameter : PublicParameter) (seed : MasterSeed) :
    Pr{let σ ← uniformPermutation}[¬WotsGood (Spec.keccakOf σ) parameter seed] ≤
      ((keyBound * 2 ^ 160 : ℕ) : ℝ≥0∞) * ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff := by
  let _ := SampleableType.ofFintype (Equiv.Perm KeccakState)
  exact (prob_not_wotsGood_le_messages Spec.keccakOf absorbOne readState keccak_trial
      keccak_trial_inj parameter seed).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bot_le
      (badStates_div_le readState (2 ^ 1344) card_readState_fiber) _) bot_le)

/-- With a partially exposed permutation it suffices to charge the remaining population.
The fixed-message estimate is weighted by the probability of the exposure, not a new
unconditional estimate per transcript. -/
theorem prob_agrees_keccak_le [ShakeTable] (parameter : PublicParameter) (D : Finset KeccakState)
    (t : KeccakState → KeccakState) (ht : Set.InjOn t D) (key : Concrete.OtsKey) {m : HashInput}
    (hm : m.length = hashBytes)
    (hfresh : ∀ c < selectionCutoff, absorbOne (trial parameter key.1 key.2.1 key.2.2 m c) ∉ D)
    (hd : 2 ^ 18 * #D ≤ Fintype.card KeccakState) :
    Pr{let σ ← uniformPermutation}[Agrees D t σ ∧
        ¬KeyGood (Spec.keccakOf σ) parameter key.1 key.2.1 key.2.2 m] ≤
      ((2047 : ℝ≥0∞) / 2048) ^ selectionCutoff *
        Pr{let σ ← uniformPermutation}[Agrees D t σ] := by
  let _ := SampleableType.ofFintype (Equiv.Perm KeccakState)
  have hr := exposed_rate_le (N := Fintype.card KeccakState) Fintype.card_pos
    (badStates_mul_le readState (2 ^ 1344) card_readState_fiber) hd
  exact (prob_agrees_not_keyGood_le Spec.keccakOf absorbOne readState keccak_trial
      keccak_trial_inj parameter D t ht key hm hfresh).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bot_le hr _) bot_le)

end leanSphincs.Quantum.Selection

end
