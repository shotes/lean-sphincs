module

public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a signature scheme in the quantum random permutation model (QRPM), with
`numUsers` users, each with a key generated from its own seed, the seeds sampled independently;
security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key, makes parallel XOR superposition queries to the shared
random permutation `π` and its inverse `π⁻¹` (`width` slots per round; the direction of each slot
can be chosen in superposition, independently of the other slots), and makes classical signing
requests for any user. It wins if it returns
a user, a message, and a verifying signature that the signing oracle never returned for that user
and message on the same run.

The game returns whether the adversary wins and a count for each kind of work of the run
(`QueryKind`). A counting mode is a set of kinds: the work of a run in that mode is the sum of its
counts of these kinds. Security in a mode, up to `maxSignings` signatures, bounds for every
adversary the probability that it wins with work at most `q` in that mode and with at most
`maxSignings` signing requests for the user of the forgery (`signTarget`).

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `QReg`, `QComp`, `QComp.act`, `QComp.pi`, `SubInstrument.relabel`.
- **Mathlib**: `ENNReal`, `Finset`, `Finset.sum`.
-/

@[expose] public section

open _root_.Quantum
open scoped ENNReal

namespace leanSphincs.Model.Quantum

/-- The kinds of work that the quantum game counts. Unlike in the classical game
(`Model/SufCma.lean`), where every resource that can be part of a budget is a `QueryKind`, these
kinds do not cover all of the adversary's resources: parallelism is a resource as well, but it is
not counted here. It is the separate parameter `width` (the number of slots queried in one round) of
the adversary, of the game and of the security notion. -/
inductive QueryKind where
  /-- All classical signing requests across all users, including repeats and failures. -/
  | sign
  /-- Classical signing requests for the user of the forgery only. -/
  | signTarget
  /-- The adversary's quantum permutation rounds (each round evaluates `width` slots in parallel). -/
  | direct
deriving DecidableEq

/-- A count for each kind of work. -/
abbrev QueryCounts := QueryKind → ℕ

/-- The work of a run in the counting mode `countingMode`: the sum of its counts of the kinds in
`countingMode`. -/
def QueryCounts.work (counts : QueryCounts) (countingMode : Finset QueryKind) : ℕ :=
  ∑ kind ∈ countingMode, counts kind

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a user and a message, answered classically by a signature
under the key of that user, or by `none` if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle (Fin numUsers × Message) (Option Signature)

/-- An adversary against `numUsers` users: from their public keys, a quantum computation that
queries `π` and `π⁻¹` (`width` slots in parallel per round; the direction of each slot can be
chosen in superposition, independently of the other slots)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers width : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumOracleComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult where
  /-- Whether the forgery verifies under the chosen user's public key and is fresh. -/
  won : Bool
  /-- The work of the run, for each kind; `sign` is summed over all users, and `signTarget` counts
  the signing requests for the user of the forgery only. -/
  counts : QueryCounts

/-- Every signing request and its answer, in order, including repeats and failed requests. -/
abbrev SigningLog (numUsers : ℕ) (Message Signature : Type) :=
  List ((Fin numUsers × Message) × Option Signature)

/-- The quantum counterpart of running the adversary with `countedOracles` in `Model/SufCma.lean`.
The held register can change type at each step, so `go` carries the signing log and permutation
round count through the program explicitly. -/
noncomputable def runAdversary {numUsers width : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (secretKeys : Fin numUsers → SecretKey)
    (program : QuantumOracleComp
      (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)) :
    QuantumOracleComp (QuantumRandomPermutationOracles width)
      ((Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ) :=
  go program [] 0
where
  go : {A : QReg} →
      QComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
        A UnitRegister (Fin numUsers × Message × Signature) →
      SigningLog numUsers Message Signature → ℕ →
      QComp (QuantumRandomPermutationOracles width) A UnitRegister
        ((Fin numUsers × Message × Signature) × SigningLog numUsers Message Signature × ℕ)
    -- Return the forgery with the final log and round count.
    | _, .pure forgery, log, rounds => .pure (forgery, log, rounds)
    -- Local operations leave the log and round count unchanged.
    | _, .liftBind (.prim op) next, log, rounds =>
        .liftBind (.prim op) fun resp ↦ go (next resp) log rounds
    -- Forward all `width` slots together and count one `direct` round.
    | _, .liftBind (.query (.inl port) E ℓ) next, log, rounds =>
        .liftBind (.query (.inl port) E ℓ) fun resp ↦ go (next resp) log (rounds + 1)
    -- Sign under the requested user's key and log the answer even when it is `none`.
    | _, .liftBind (.query (.inr req) _ ℓ) next, log, rounds =>
        (runClassical (scheme.sign (secretKeys req.1) req.2)).bind fun answer ↦
          -- The signer leaves the register untouched. Relabel it without measuring it
          -- to give `next` the signing port's unit register paired with the workspace.
          (QComp.act (SubInstrument.relabel ℓ)).bind fun _ ↦
            go (next ⟨answer⟩) (log ++ [(req, answer)]) rounds

/-- The game: for each user, sample a seed and generate a key pair, run the adversary on all public
keys with `runAdversary`, and verify the returned forgery under the chosen user's public key, all
over the same random permutation. A new signature on a previously signed message still counts as a
forgery. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width : ℕ) (adversary : Adversary numUsers width PublicKey Message Signature) :
    QuantumOracleComp (QuantumRandomPermutationOracles width) GameResult := do
  -- Sample an independent seed and generate the key pair for each user.
  let keys ← QComp.pi fun _ : Fin numUsers ↦ do
    let seed ← runProb scheme.sampleSeed
    runClassical (scheme.generateKeys seed)
  let publicKeys := fun user ↦ (keys user).1
  let secretKeys := fun user ↦ (keys user).2
  -- Run the adversary on all public keys, recording signing requests and permutation rounds.
  let ((user, message, signature), log, rounds) ←
    runAdversary scheme secretKeys (adversary publicKeys)
  -- Verify the forgery under the chosen user's public key.
  let verified ← runClassical (scheme.verify (publicKeys user) message signature)
  return {
    won := verified && decide (((user, message), some signature) ∉ log)
    counts := fun kind ↦ match kind with
      | .direct => rounds
      | .sign => log.length
      | .signTarget => log.countP fun entry ↦ entry.1.1 = user }

/-- The probability that the adversary wins the game with work at most `q` in the counting mode
`countingMode` and with at most `maxSignings` signing requests for the user of the forgery, over a
uniform random permutation and independent user seeds. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width maxSignings : ℕ) (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Message Signature) : ℝ≥0∞ :=
  runWithRandomPermutation width (forgeryGame scheme width adversary)
    {r | r.won = true ∧ r.counts.work countingMode ≤ q ∧
      r.counts .signTarget ≤ maxSignings}

/-- Strong unforgeability for up to `maxUsers` users, up to `maxSignings` signatures of the user
of the forgery, in the counting mode `countingMode`: for every number of users from `1` to
`maxUsers` and every adversary making `width` parallel superposition permutation queries per
round, the probability that the adversary wins with work at most `q` in `countingMode` and with at
most `maxSignings` signing requests for the user of the forgery is at most `bound`. `maxSignings`
does not limit the signing requests for the other users. Work of a kind outside `countingMode` is
not charged to `q`. With `maxUsers = 0` there is no number of users to bound, and every scheme
satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers width maxSignings : ℕ) (countingMode : Finset QueryKind)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Message Signature,
    advantage scheme width maxSignings countingMode q adversary ≤ bound

end leanSphincs.Model.Quantum
