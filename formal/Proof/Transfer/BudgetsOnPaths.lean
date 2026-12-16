module

public import Proof.Transfer.QueryCost
public import Model.Correctness

@[expose] public section

/-!
# Correctness and the signing bound with bounds on every path, a proof device

`Model.Correct` and `Model.SignsWithin` count the adversary's work inside their games and bound the
probability of a failure within the budgets. The proofs bound the adversary's queries on every path
of its computation instead, in games without counts (`CorrectOnPaths`, `SignsWithinOnPaths`).
`Proof/Transfer/BudgetsInEvent.lean` derives the notions of the model from these.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The correctness game without counts: it returns whether it accepts. -/
def plainCorrectnessGame (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : OracleComp RandomPermutationOracles (Seed × Message)) :
    OracleComp RandomPermutationOracles Bool := do
  let (seed, message) ← adversary
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let response ← scheme.sign secretKey message
  match response with
  | some signature => scheme.verify publicKey message signature
  | none => pure false

/-- Correctness up to `failure` against adversaries that make at most `q ≥ 1` calls of `π` and
`π⁻¹` on every path. -/
def CorrectOnPaths (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : OracleComp RandomPermutationOracles (Seed × Message),
    QueryCostAtMost adversary permutationCallCost q →
      Pr{let accepted ← runWithRandomPermutation (plainCorrectnessGame scheme adversary)}[
        accepted = false] ≤ failure q

/-- The signing-cost game without the adversary's counts: it returns the answer and the signer's
calls of `π` for the adversary's message. -/
noncomputable def plainSigningCostGame
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message) :
    OracleComp RandomPermutationOracles (Option Signature × ℕ) := do
  let seed ← liftM scheme.sampleSeed
  let (publicKey, secretKey) ← scheme.generateKeys seed
  let message ← simulateQ
    (QueryImpl.ofLift RandomPermutationOracles (OracleComp RandomPermutationOracles) +
      (scheme.sign secretKey : QueryImpl (Message →ₒ Option Signature) _)) (adversary publicKey)
  withQueryCost permutationCallCost (scheme.sign secretKey message)

/-- The signing bound against adversaries that make at most `q` calls of `π` and `π⁻¹` and at most
`maxSignings` signing requests on every path. -/
def SignsWithinOnPaths
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings calls : ℕ) (failure : ℕ → ℝ≥0∞) : Prop :=
  ∀ q : ℕ, ∀ adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Message,
    (∀ publicKey, QueryCostAtMost (adversary publicKey) ownCalls q) →
    (∀ publicKey, QueryCostAtMost (adversary publicKey) signingRequests maxSignings) →
      Pr{let out ← runWithRandomPermutation (plainSigningCostGame scheme adversary)}[
        out.1 = none ∨ calls < out.2] ≤ failure q

end leanSphincs.Transfer

end
