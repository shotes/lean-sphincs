module

public import Model.SufCma

/-!
# Seed-recovery resistance under chosen-message attacks

The seed-recovery game of a signature scheme in the random permutation model, with one key.
The challenger generates `(pk, sk)` from a sampled seed; the adversary receives `pk`, may query
coins, `π`, `π⁻¹`, and the signing oracle of the SUF-CMA game (`Model/SufCma.lean`) with one user
(with no bound on signing requests), and outputs a candidate seed `seed'`. The adversary wins if
re-deriving a public key from `seed'` yields `pk`. The game counts the work of a run by kind, as the
SUF-CMA game does; re-derivation calls of `π` are recorded under `QueryKind.verifier`. Security in a
counting mode bounds, for every adversary, the probability that it wins with work at most `q` in
that mode. In a mode that charges `.verifier`, a winning run has work at least the cost of the
re-derivation, so the advantage is `0` below it.

## Motivation

This notion shows that in a future in which we are not happy with 159 bits of security anymore,
a proof-of-seed using a sufficiently secure non-interactive argument of knowledge would
yield a higher security level. Concretely, the future proof-of-seed would prove an NP relation with
`pk` as the statement and any valid `seed` that rederives `pk` as the witness. By knowledge
soundness, showing such a proof of seed reduces to breaking the game specified here.

The game is necessary for this, not sufficient. The adversary of the game sees no proof of seed, so
the argument must also be zero knowledge with simulation extractability, so that proofs can be
simulated and a seed extracted in their presence. It must be bound to a message (a signature of
knowledge), or a proof could be attached to any transaction. The relation is relative to `π`, so it
is an NP relation only for a fixed permutation, Keccak-f[1600]. And it must check all of key
generation: the first 20 bytes of the public key come from one call of `π` on the seed, so a
relation that checks only them binds 160 bits.

We state the game without explicitly formalizing proof-of-seed or arguments of knowledge, because
this formalization is about our signature scheme being prepared for the future and not about any choice
of proof-of-seed implementation.

SUF-CMA (`Model/SufCma.lean`) bounds `QueryKind.targetSigningRequests`. Seed-recovery resistance
also holds without a fixed signing cap.

## External dependencies

Besides the definitions of `Model/`, this module depends on:
- **VCVio**: `OracleComp`, `ProbComp`, `simulateQ`, `OracleSpec.QueryLog`, and the output
  distribution of an `OracleComp`.
- **PolyFun** (through VCVio): the probability of an event, `Pr{…}[…]` (`prEvent`).
- **Mathlib**: `ENNReal`, `Finset`.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- An adversary against seed recovery: from the public key, a computation that queries coins, `π`,
`π⁻¹` and the signing oracle of one user, and returns a candidate seed. -/
abbrev SeedAdversary (Seed PublicKey Message Signature : Type) :=
  PublicKey → OracleComp (RandomPermutationOracles + SigningOracle 1 Message Signature) Seed

/-- The seed-recovery game: the game samples a seed and generates a key pair from it. The
adversary is given the public key, may query coins, `π`, `π⁻¹` and the signing oracle of the one
user (`countedOracles`), and returns a candidate seed. The game then re-derives a public key from
that candidate. It returns whether the re-derived public key equals the original one, and the counts
of the run (the calls of the re-derivation are recorded under `.verifier`). -/
noncomputable def seedRecoveryGame [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (adversary : SeedAdversary Seed PublicKey Message Signature) :
    OracleComp RandomPermutationOracles (Bool × QueryCounts) := do
  -- sample the seed
  let seed ← liftM scheme.sampleSeed
  -- generate the keys, counting key generation's calls of `π`
  let ((publicKey, secretKey), keygenCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys seed)
  -- run the adversary on the public key, with access to coins, `π`, `π⁻¹` and the signing oracle
  -- of the one user, starting from an empty transcript and zero counts; it returns a candidate
  -- seed, and the oracles leave the signing transcript (unused here) and the counts `signingRequests`,
  -- `direct` and `signer`
  let (candidate, _log, counts) ←
    (simulateQ (countedOracles scheme fun _ : Fin 1 ↦ secretKey) (adversary publicKey)).run ([], 0)
  -- re-derive a public key from the candidate seed, counting its calls of `π` as `verifier`
  let ((derivedKey, _), verifyCalls) ←
    withQueryCost permutationCallCost (scheme.generateKeys candidate)
  -- the adversary wins if the re-derived public key matches `publicKey`; the counts of the run are
  -- those of the adversary's phase, of key generation and of the re-derivation
  return (decide (derivedKey = publicKey),
    counts + QueryCounts.single .keygen keygenCalls + QueryCounts.single .verifier verifyCalls)

/-- The advantage in the random permutation model (RPM): the probability that the adversary wins the
seed-recovery game with work at most `q` in the counting mode `countingMode`. The probability is
over the seed, the adversary's coins and the choice of a uniformly random `π`, which the adversary
does not know in advance. -/
noncomputable def seedRecoveryAdvantage [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (countingMode : Finset QueryKind) (q : ℕ)
    (adversary : SeedAdversary Seed PublicKey Message Signature) : ℝ≥0∞ :=
  Pr{let ⟨recovered, counts⟩ ← runWithRandomPermutation (seedRecoveryGame scheme adversary)}[
    recovered = true ∧ counts.work countingMode ≤ q]

/-- `securityBits` bits of seed-recovery resistance under chosen-message attacks in the random
permutation model (RPM), in the counting mode `countingMode`, with no limit on signing requests: for
every adversary and every `q ≥ 1`, the probability that the adversary wins the seed-recovery game
with work at most `q` in `countingMode` is at most `q · 2^-securityBits`. Work of a kind outside
`countingMode` is not charged to `q`.

This is the notion in the RPM, not one for a fixed `π`: the probability is also over the choice of a
uniformly random `π` (`seedRecoveryAdvantage`), and the adversary's work is measured in what the
game counts, so its own computation is not bounded. -/
def SeedRecoveryResistant [DecidableEq PublicKey]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (countingMode : Finset QueryKind) (securityBits : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ adversary : SeedAdversary Seed PublicKey Message Signature,
    seedRecoveryAdvantage scheme countingMode q adversary ≤
      (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ securityBits

end leanSphincs.Model

end
