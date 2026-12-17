module

public import Model.Costs

/-!
# Strong unforgeability (SUF-CMA)

The SUF-CMA game of a signature scheme in the random permutation model, with `numUsers` users, each
with a key generated from its own seed, the seeds sampled independently; security bounds the
adversary for every number of users from 1 to `maxUsers`. The adversary asks for signatures under the
key of any user and wins with a new signature under the key of any user. The game returns whether the
adversary wins and a count for each kind of work of the run (`QueryKind`). A counting mode is a set
of kinds: the work of a run in that mode is the sum of its counts of these kinds. Security in a mode,
up to `maxSignings` signatures, bounds for every adversary the probability that it wins with work at
most `q` in that mode and with at most `maxSignings` signing requests for the user of the forgery.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`, `ProbComp`, `QueryImpl`, `simulateQ`, `OracleSpec.QueryLog`, and the
  output distribution of an `OracleComp`.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`), and
  `Fin.mOfFn`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`, `Pi.single`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

/-- The kinds of work that the game counts. -/
inductive QueryKind where
  /-- `q_S`: the adversary's signing requests, for all users. -/
  | sign
  /-- `q_Target`: the adversary's signing requests for the user of its forgery. -/
  | signTarget
  /-- `q_H`: the adversary's own calls of `π` and `π⁻¹`. -/
  | direct
  /-- `q_Gen`: the calls of `π` of key generation, for all users. -/
  | keygen
  /-- `q_Sign`: the calls of `π` of the signer, over all signing requests. -/
  | signer
  /-- `q_Verify`: the calls of `π` of the verification of the adversary's output. -/
  | verifier
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The count `n` for `kind`, and zero for the other kinds. -/
def QueryCounts.single (kind : QueryKind) (n : ℕ) : QueryCounts := Pi.single kind n

/-- The work of a run in the counting mode `countingMode`: the sum of its counts of the kinds in
`countingMode`. -/
def QueryCounts.work (counts : QueryCounts) (countingMode : Finset QueryKind) : ℕ :=
  ∑ kind ∈ countingMode, counts kind

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a user and a message, answered by a signature under the key of
that user, or by nothing if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) :=
  Fin numUsers × Message →ₒ Option Signature

/-- An adversary against `numUsers` users: from their public keys, a computation that queries coins,
`π`, `π⁻¹` and the signing oracle, and returns a user, a message and a signature. -/
abbrev Adversary (numUsers : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    OracleComp (RandomPermutationOracles + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the adversary wins. -/
  won : Bool
  /-- The work of the run, for each kind; `sign`, `keygen` and `signer` are summed over the users,
  and `signTarget` counts the signing requests for the user of the forgery only. -/
  counts : QueryCounts

/-- The adversary's oracles in the game, with the transcript of the signing oracle and the counts as
state. A coin or a call of `π` or `π⁻¹` is passed on, a call counted as `direct`. A signing request
for a user is counted as `sign` and answered by the signer with that user's secret key, whose calls
of `π` are counted as `signer`; the user, the message and the answer are added to the transcript. -/
noncomputable def countedOracles {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey) :
    QueryImpl (RandomPermutationOracles + SigningOracle numUsers Message Signature)
      (StateT (QueryLog (SigningOracle numUsers Message Signature) × QueryCounts)
        (OracleComp RandomPermutationOracles))
  -- a coin, or a call of `π` or `π⁻¹`
  | .inl t => do
      -- count the call as `direct` (a coin costs nothing)
      modify fun state ↦ (state.1, state.2 + QueryCounts.single .direct (permutationCallCost t))
      -- pass the query on
      liftM (RandomPermutationOracles.query t)
  -- a signing request for `user`
  | .inr (user, message) => do
      -- sign the message with the user's secret key, counting the signer's calls of `π`
      let (answer, calls) ←
        liftM (withQueryCost permutationCallCost (scheme.sign (secretKeys user) message))
      -- add the user, the message and the answer to the transcript; count one `sign` and the
      -- signer's calls
      modify fun state ↦ (state.1 ++ [⟨(user, message), answer⟩],
        state.2 + QueryCounts.single .sign 1 + QueryCounts.single .signer calls)
      -- answer the adversary
      return answer

/-- The game: for each user, the game independently samples a seed and generates a key pair from it.
The adversary is given all public keys, may query coins, `π`, `π⁻¹` and the signing oracle
(`countedOracles`), and returns a user, a message and a signature. The game then verifies the
message and the signature under that user's public key. The adversary wins when the verifier accepts
and the signing oracle never answered that message for that user with that signature. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : Adversary numUsers PublicKey Message Signature) :
    OracleComp RandomPermutationOracles GameResult := do
  -- for each user in turn, sample a seed and generate the keys, counting key generation's calls
  -- of `π`
  let keys ← Fin.mOfFn numUsers fun _ ↦ do
    let seed ← liftM scheme.sampleSeed
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  let publicKeys := fun user ↦ (keys user).1.1
  let secretKeys := fun user ↦ (keys user).1.2
  -- run the adversary on the public keys, with access to coins, `π`, `π⁻¹` and the signing oracle,
  -- starting from an empty transcript and zero counts; it returns its forgery, and the oracles
  -- leave the signing transcript and the counts `sign`, `direct` and `signer`
  let ((user, message, signature), log, counts) ←
    (simulateQ (countedOracles scheme secretKeys) (adversary publicKeys)).run ([], 0)
  -- verify the forgery under the user's public key, counting the verifier's calls of `π`
  let (verified, verifierCalls) ←
    withQueryCost permutationCallCost (scheme.verify (publicKeys user) message signature)
  return {
    -- the adversary wins if the forgery verifies and the signing oracle never answered its message
    -- for its user with its signature
    won := verified &&
      decide (¬∃ entry ∈ log, entry.1 = (user, message) ∧ entry.2 = some signature)
    -- the counts of the adversary's phase, of key generation for all users, of the signing
    -- requests for the user of the forgery (its entries in the transcript) and of the verification
    counts := counts + QueryCounts.single .keygen (∑ user, (keys user).2) +
      QueryCounts.single .signTarget (log.countP fun entry ↦ entry.1.1 = user) +
      QueryCounts.single .verifier verifierCalls }

/-- The probability that the adversary wins the game with work at most `q` in the counting mode
`countingMode` and with at most `maxSignings` signing requests for the user of the forgery, over the
seeds, the adversary's coins and the random permutation. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers PublicKey Message Signature) : ℝ≥0∞ :=
  Pr{let result ← runWithRandomPermutation (forgeryGame scheme adversary)}[
    result.won = true ∧ result.counts.work countingMode ≤ q ∧
      result.counts .signTarget ≤ maxSignings]

/-- `securityBits` bits of SUF-CMA security for up to `maxUsers` users, up to `maxSignings`
signatures of the user of the forgery, in the counting mode `countingMode`: for every number of
users from 1 to `maxUsers`, every adversary and every `q ≥ 1`, the probability that the adversary
wins with work at most `q` in `countingMode` and with at most `maxSignings` signing requests for the
user of the forgery is at most `q · 2^-securityBits`. `maxSignings` does not limit the signing
requests for the other users. Work of a kind outside `countingMode` is not charged to `q`. With
`maxUsers = 0` there is no number of users to bound, and every scheme satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers : ℕ) (maxSignings : ℕ) (countingMode : Finset QueryKind)
    (securityBits : ℕ) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : Adversary numUsers PublicKey Message Signature,
    advantage scheme maxSignings countingMode q adversary ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
