module

public import Model.Costs

/-!
# Correctness of a signature scheme

A scheme is correct in the random permutation model when no adversary finds a seed and a message
for which signing fails under the keys of that seed: the signer returns no signature, or the verifier
rejects the signature it returns. The adversary chooses the seed and the message after its calls of
`π` and `π⁻¹`. The game counts these calls, and correctness bounds the probability that signing fails
with at most `q` of them.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp` and its output distribution.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The correctness game: the adversary queries coins, `π` and `π⁻¹`, and then chooses a seed and a
message. The game generates a key pair from that seed, signs the message with the secret key, and
verifies the resulting signature under the public key. It accepts if the signer returns a signature
and the verifier accepts it. It returns whether it accepts and the number of calls of `π` and `π⁻¹`
made by the adversary. -/
noncomputable def correctnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    OracleComp RandomPermutationOracles (Bool × ℕ) := do
  -- the adversary, its calls of `π` and `π⁻¹` counted (a coin costs nothing)
  let ((seed, message), calls) ← withQueryCost permutationCallCost adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey message
  match response with
  | some signature => return (← scheme.verify publicKey message signature, calls)
  | none => return (false, calls)

/-- Correctness up to `failure`: for every adversary and every `q ≥ 1`, the probability that the
correctness game, run against the lazily sampled random permutation, rejects with at most `q` calls
of `π` and `π⁻¹` by the adversary is at most `failure q`. The calls of key generation, of the signer
and of the verifier are not charged to `q`. The adversary may exceed `q` in some runs, but those runs
are not part of the event whose probability is bounded. -/
def Correct (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : OracleComp RandomPermutationOracles (Seed × Message),
    Pr{let ⟨accepted, adversaryCalls⟩ ← runWithRandomPermutation (correctnessGame scheme adversary)}[
      accepted = false ∧ adversaryCalls ≤ q] ≤ failure q

end leanSphincs.Model

end
