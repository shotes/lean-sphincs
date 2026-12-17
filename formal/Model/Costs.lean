module

public import Model.SignatureScheme

/-!
# The costs of the honest parties

The work of the honest parties, in calls of `π`. The worst case of key generation and of one
verification, with probability one over the random permutation (`CostsAtMost`). A signature within a
number of calls, for a message chosen by an adversary that sees the public key and earlier
signatures, except with a small probability (`SignsWithin`); the game counts the adversary's calls
and signing requests, and the bound is on runs within the budgets.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`, `OracleComp.construct`, `ProbComp`, `QueryImpl`, `QueryImpl.ofLift`,
  `simulateQ`, and the output distribution of an `OracleComp`.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Model

/-- A computation with the total cost of the queries it makes, a query `t` costing `cost t`. -/
noncomputable def withQueryCost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (cost : ι → ℕ)
    (oa : OracleComp spec α) : OracleComp spec (α × ℕ) :=
  OracleComp.construct (fun a ↦ pure (a, 0))
    (fun t _ next ↦ do
      let u ← liftM (spec.query t)
      let r ← next u
      pure (r.1, cost t + r.2)) oa

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The fixed costs of the honest parties: with probability one over the random permutation, key
generation from any seed makes at most `keygenCalls` calls of `π`, and a verification of any message
and signature at most `verifyCalls`. -/
structure CostsAtMost
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (keygenCalls verifyCalls : ℕ) : Prop where
  keygen : ∀ seed : Seed,
    Pr{let ⟨_keys, calls⟩ ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.generateKeys seed))}[keygenCalls < calls] = 0
  verify : ∀ (publicKey : PublicKey) (message : Message) (signature : Signature),
    Pr{let ⟨_accepted, calls⟩ ← runWithRandomPermutation
        (withQueryCost permutationCallCost (scheme.verify publicKey message signature))}[
      verifyCalls < calls] = 0

/-- The adversary's own calls of `π` and `π⁻¹`, one each; coins and signing requests cost nothing here. -/
def ownCalls : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl t => permutationCallCost t
  | .inr _ => 0

/-- The adversary's signing requests, one each. -/
def signingRequests : RandomPermutationOracles.Domain ⊕ Message → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- The signing-cost game: the game samples a seed and generates a key pair from it. The
adversary is given the public key, may query coins, `π`, `π⁻¹` and a signing oracle for the secret
key, and outputs a message. The game then signs that message with the secret key. It returns the
signer's answer (a signature or none), the number of calls of `π` the signer makes for that message,
the number of the adversary's own calls of `π` and `π⁻¹`, and the number of its signing requests. -/
noncomputable def signingCostGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message) :
    OracleComp RandomPermutationOracles (Option Signature × ℕ × ℕ × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  -- the adversary, its own calls of `π` and `π⁻¹` and its signing requests counted
  let ((message, adversaryCalls), requests) ← simulateQ
    (QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
      (scheme.sign secretKey : QueryImpl (Message →ₒ Option Signature) _))
    (withQueryCost signingRequests (withQueryCost ownCalls (adversary publicKey)))
  let (answer, calls) ← withQueryCost permutationCallCost (scheme.sign secretKey message)
  return (answer, calls, adversaryCalls, requests)

/-- Signing within `calls` calls of `π`, for a message an adversary chooses: for every adversary and
every `q`, the probability that the signer of the adversary's message returns no signature or makes
more than `calls` calls of `π`, with at most `q` calls of `π` and `π⁻¹` and at most `maxSignings`
signing requests by the adversary, is at most `failure q`, the key coming from a sampled seed
(`signingCostGame`). The adversary may exceed either budget in some runs, but those runs are not part
of the event whose probability is bounded. -/
def SignsWithin
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message,
    Pr{let ⟨answer, signerCalls, adversaryCalls, requests⟩ ←
        runWithRandomPermutation (signingCostGame scheme adversary)}[
      (answer = none ∨ calls < signerCalls) ∧ adversaryCalls ≤ q ∧ requests ≤ maxSignings] ≤
        failure q

end leanSphincs.Model

end
