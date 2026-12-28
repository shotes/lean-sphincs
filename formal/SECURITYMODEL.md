# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game records the following counts (`QueryKind`).

| Counter | What it counts |
|---|---|
| `signingRequests` | Signing requests across all users. |
| `targetSigningRequests` (`q_Target`) | Signing requests for the user of the forgery. |
| `direct` | The adversary's own calls to `π` and `π⁻¹`. |
| `keygen` | Calls to `π` during key generation for all users. |
| `signer` | Calls to `π` made by all signers across all signing requests. |
| `verifier` | Calls to `π` when verifying the forgery. |

Both request counters include repeated requests and requests that return no signature.
The reference signer and verifier do not enforce the signing limits. The classical theorems cover a classical
adversary in the random permutation model. They give no bound for a quantum adversary or for Keccak-f[1600] itself.
The next section explains what the model assumes.

## Notions in the random permutation model

Every notion of `Model/` is a notion in the random permutation model (RPM): strong unforgeability, and also
correctness, seed-recovery resistance and the costs of the honest parties. The algorithms of a scheme and the games
are written relative to a permutation `π` of the Keccak state, and each advantage or predicate runs its game with a
uniformly random `π` (`runWithRandomPermutation`). All parties use the same `π`, and the adversary can call `π` and
`π⁻¹`. This means:

- **`π` is random, and chosen as part of the game.** A probability is over the choice of `π` together with the seeds
  and the adversary's coins, for an adversary that is fixed before `π` is chosen. An adversary cannot depend on `π`
  other than through its calls.
- **Work is counted in calls.** The games count calls of `π` and `π⁻¹`, and signing requests where there are any. The
  adversary's own computation is not counted and not bounded.
- **Nothing is said about Keccak-f[1600] itself.** A theorem in the RPM bounds attacks that use the permutation only
  through calls. It gives no bound for an attack that uses the structure of Keccak-f.

How a notion relates to one without an idealized primitive differs between the notions:

- **Strong unforgeability and seed-recovery resistance.** SUF-CMA has a standard meaning for a fixed hash function,
  with the adversary's running time as its work. `StronglyUnforgeable` is not that notion but its counterpart in the
  RPM, with a random `π` and the work in calls. The same holds for `SeedRecoveryResistant`.
- **Correctness.** In the correctness game (`Model/Correctness.lean`) the adversary chooses the seed and the message,
  and the game has no secret. For a fixed `π`, an adversary could have a seed and a message for which signing fails
  built in, whenever there is one, so the notion would only be meaningful for a scheme that never fails. leanSPHINCS
  can fail: the signer returns no signature when one of its searches reaches its limit of `2^32` attempts. A `π` that
  the adversary does not know in advance is what makes the notion meaningful, and its bound grows with the
  adversary's calls.
- **Signing costs.** `SignsWithin` (`Model/Costs.lean`) is like unforgeability in this respect: the game samples the
  seed and the adversary only sees the public key and signatures, so a bad message cannot be built in.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 920 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 920) / 2^159`.

A verification that accepts makes exactly 920 calls, and all of them count toward `q`. So in the one-user theorems
the event is empty for `q < 920`, and the bound `q / 2^159` has content only from `q = 920` on. The bound in the
mode `{q_H}` (`{direct}`) is not a headline theorem: it follows from the one-user theorems and the verification
cost of `Statements/Costs.lean`, and is stated only here. Read as `q / 2^k` for every `q ≥ 1`, it gives
`159 − log₂ 921 ≈ 149.15` bits; for `q ≥ 920` it is at most `q / 2^158`.

### How close the signing limits are to 159 bits

The signing limits are set by the FORS term: the probability that a digest call of the adversary falls on a FORS
instance whose selected leaves were all opened by earlier signatures. At the limit, this probability per digest call
is about `2^-161.24` for `standard` (130,687 signatures) and `2^-159.35` for `automated` (33,981,680 signatures),
computed with the formula of the SPHINCS+ submission (v3.1, §7.1.1) for `t = 2^10`, `k = 17` and `2^20` or `2^30`
kept FORS instances. The largest number of signatures for which this probability stays at most `2^-159` is 180,621
for `standard` and 36,330,576 for `automated`. The automated limit is 93.5% of it, so the 159 bits of the
automated profile are nearly tight: an adversary that takes all the signatures and then makes `q` digest calls
forges with probability about `q · 2^-159.35`. The attack needs about `2^43.5` calls of the signer, which the mode
`{direct, verifier}` does not charge.

That this attack is the best one is a heuristic. The submission's formula adds the FORS term to `2^-160`, for a
call that hits a given 160-bit hash value, and gives 159.49 bits for `standard` and 158.64 bits for `automated`.
These figures estimate an attack; they are not bits in the sense of our theorems, and are not comparable with them.

## The multi-user theorems

`multiUserUnforgeabilityStandardSignMode` and `multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`)
are multi-user security theorems, taking into account how security degrades when the attacker has the option of attacking a big set of users (instead of just targeting a single one).

The counting mode `{direct, signingRequests, verifier}` charges one unit per signing request to any user.
The signers' internal calls to `π` are recorded separately under `signer` and do not contribute to `q` in this mode.

With one user, the limit bounds all signatures, so the signer's calls of `π` are bounded too. However, in the
multi-user setting the adversary can cause Alice to sign as many times as it wants, even if Alice is not the target
that gets attacked. This unlimited signing is an issue: the proof replaces the hash function with random oracles, and
this step loses `Q² / 2^509`, where `Q` is the number of `π` calls of all parties. If we did not count the signing
requests, the adversary could use them to bloat up that term and reduce security.

Charging the signing requests linearly has a cost: an adversary that only asks every user for its limit of
signatures has already spent `q ≥ users · limit`. At `2^40` users that is `2^57.00` for `standard` and `2^65.02`
for `automated`, so the bound is at least `2^-83.00` and `2^-78.98` however few calls of `π` the adversary makes.
In the proof, the signing requests enter only through the term `Q² / 2^509`: for the signatures of `2^40` users at
their limit, with the signing costs of `Statements/Costs.lean`, that term is below `2^-340`.

### Bits on one scale

Security in a counting mode implies security in every larger mode, and security for `N` users implies it for fewer.
So the one-user theorems also hold in the mode `{direct, signingRequests, verifier}`, and all the theorems can be
read in that mode:

| Users | `standard` | `automated` | From |
|---|---|---|---|
| 1 | 159 | 159 | `unforgeabilityStandardUsers`, `unforgeabilityAutomatedUsers` |
| up to `2^10` | 154 | 155 | the multi-user theorems |
| up to `2^20` | 148 | 151 | the multi-user theorems |
| up to `2^30` | 144 | 147 | the multi-user theorems |
| up to `2^40` | 140 | 144 | the multi-user theorems |

The loss with many users comes from `coverMax` (`Proof/MultiUser/Cover/Covered.lean`): an adversary that sees the
signatures of all users attacks the key whose signatures cover the largest fraction of digests, so the bound pays
the expected maximum over users of that fraction, not a factor for multi-target search. A key keeps only `2^20` or
`2^30` FORS instances, so this maximum grows with the number of users. The multi-user proof also pays `6 / 2^160` per
hash call for the 160-bit values (`Proof/MultiUser/Reduction/ForgeryBound.lean`); with this term the multi-user
theorems give at most 157 bits even for one user, which is why the table takes the one-user row from the one-user
theorems.

### One profile for all users

The multi-user game runs one `scheme`, so all users use the same profile: all users are `standard`, or all are `automated`.
The definition does not cover a mix of users of both profiles that share the same permutation (Keccak-f).

#### Why one profile suffices

Security for a mix of profiles follows from security for each profile alone by a generic reduction. Take an
adversary `A` against users of both profiles. For each profile, a reduction plays the game for that profile alone.
It forwards the public keys and signing requests of that profile's users. It simulates the users of the other
profile honestly: it generates their keys and answers their signing requests itself, with the shared random
permutation. When `A` forges for a user of the reduction's profile, the reduction outputs the same forgery and wins
with the same signing requests for that user; otherwise it outputs any forgery. Each profile keeps its own signing
limit (130,687 for `standard`, 33,981,680 for `automated`), and each reduction is held to the limit of its profile.
So the advantage of `A` is at most the sum of the two reductions' advantages. If the profiles give `k₁` and `k₂`
bits of security and each reduction does at most `q` work, the sum is at most
`q / 2^k₁ + q / 2^k₂ ≤ q / 2^(min(k₁, k₂) − 1)`. That is at least `min(k₁, k₂) − 1` bits.

This holds if the costs of the simulation, the key generation and signing for the other profile's users, are
included in the query budget, that is, if the counting mode of the mixed game counts them. Otherwise, a reduction
does more work than `A`, and these costs incur an additional security loss. For signing, this loss is bounded
only if the mode counts the signing requests or the signer's calls: otherwise `A` can make any number of signing
requests for the users of the other profile at no cost, and each of them costs the reduction the signer's calls.

So it suffices to prove multi-user security for each profile separately, and a generic composition lemma, without
complicating the underlying security proofs. This is a sketch: the composition lemma is not formalized yet.

The multi-user theorems are stated in the mode `{direct, signingRequests, verifier}`, which charges neither key
generation nor the signer's calls of `π`. In that mode the condition above does not hold: the calls of `π` that a
reduction makes to generate the keys of the other profile's users and to sign for them are its own calls, but they
were not charged to `A`. So the sketch gives
security for a mix of profiles only in a larger mode, one that also charges `keygen` and `signer`, not in the mode
of `Statements/Security.lean`. No definition of `Model/` has a game with users of both profiles.

A game with users of both profiles would still give each user its own seed. One seed used to generate a key under
each profile gives two public keys from the same secret; no game of `Model/` has such a pair, and the reduction
above cannot simulate the other key without the seed of the user it attacks. This use is not covered.

## Seed-recovery resistance

`Model/SeedRecovery.lean` defines another security notion, and `Statements/SeedRecovery.lean` proves it for both
profiles: seed-recovery resistance under chosen-message attacks. Its game is the SUF-CMA game for one user with a
different goal. The game samples a seed and generates the key pair from it. The adversary gets the public key and
can call `π`, `π⁻¹` and the signing oracle. At the end it outputs a candidate seed. It wins if key generation from
the candidate gives the same public key; the candidate need not be the seed that the game sampled.

It differs from strong unforgeability as follows:

- **Users.** There is one user. The notion has no parameter for the number of users.
- **Signing limits.** There is none: the adversary may make any number of signing requests, but the signer's calls
  of `π` are charged to the adversary.
- **What is counted.** The work is counted by the same kinds (`QueryKind`). The calls of `π` of the key generation
  from the candidate are counted as `verifier`, since this is the game's final check.
- **What is charged.** The theorems are in the counting mode `{direct, signer, verifier}`: `q` counts the
  adversary's own calls of `π` and `π⁻¹`, the signer's calls of `π` over all signing requests, and the calls of the
  final key generation. The key generation at the start of the game is not charged.
- **The bound.** Bits of security are defined as for unforgeability, with the bound on the work as part of the
  event: `k` bits means that for every adversary and every `q ≥ 1`, the probability of winning with work at most `q`
  is at most `q / 2^k`. A winning run always includes the final key generation, which makes 628,748 calls for
  `standard` and 643,825,664 for `automated` (`Statements/Costs.lean`). So the event is empty, and the advantage is
  0, for `q` below these numbers, and the bound has content only above them. The best generic attack, guessing
  seeds, succeeds with probability about `(q − K) / 2^256`, where `K` is the cost of one key generation.

`seedRecoveryStandardUsers` and `seedRecoveryAutomatedUsers` give 236 bits for either profile, for one key and a
classical adversary in the random permutation model.

- **236 is not tight.** The proof bounds the number of signing requests by `(q − K) / 76,663`, where 76,663 is the
  fewest calls of `π` that a signature makes, and charges each request a bound on the calls of any signature,
  17,180,024,328 (four searches of `2^32` attempts, and 155,144 further calls). The ratio of the two is about
  224,098, or 17.8 bits. A proof that bounds the calls of all parties by the calls actually charged, `q` and the two
  key generations, would give 253 bits with the same terms. The ceiling is 256 bits, the size of the seed.
- **Many keys.** With `U` independent keys, one call of `π` tests a guessed seed against every key, so `q` guesses
  find a seed of one of them with probability about `U · q / 2^256`. At `2^40` keys no level above 216 bits can
  hold. There is no seed-recovery theorem for more than one key, nor for one seed used under both profiles.
- **Quantum adversaries.** There is no seed-recovery theorem in the quantum random permutation model. A generic
  quantum search over a 256-bit seed costs on the order of `2^128` queries.

The notion is there for a future in which 159 bits of unforgeability are no longer enough. A user could then prove
knowledge of a seed for its public key with a non-interactive argument of knowledge (a proof of seed), and the
security of that proof reduces to this game: the statement is the public key, and a witness is any seed from which
key generation gives it. We do not formalize proofs of seed or arguments of knowledge; the game is what such a
construction would rely on. The game is necessary for a proof of seed at 236 bits, not sufficient. The construction
also needs the following, which this repository does not state or prove:

- **Zero knowledge with simulation extractability.** The adversary of the game never sees a proof of seed. Once
  users publish proofs, a reduction must simulate them and extract a seed in their presence; knowledge soundness
  alone does not give this.
- **Binding to a message.** A proof whose statement is only the public key can be attached to any transaction. It
  must be a signature of knowledge, bound to the message it authorizes.
- **The relation is relative to `π`.** Key generation is defined relative to `π`. The relation "the seed gives the
  public key" is an NP relation only for a fixed permutation, Keccak-f[1600], so the extractor works with the real
  permutation, as in the instantiation step of the other theorems.
- **All of key generation.** The relation must check the whole public key. The first 20 bytes of the public key
  come from one call of `π` on the seed, so a relation that checks only them binds 160 bits.

## Correctness and signing costs

Two further notions have an adversary and a budget for its work: correctness (`Model/Correctness.lean`) and the
cost of signing (`SignsWithin` in `Model/Costs.lean`). In both, as for unforgeability, the game does not restrict
the adversary. It counts the adversary's work, and the budget is part of the event whose probability is bounded. An
adversary may exceed the budget in some runs; those runs are not part of the event. For an adversary that stays
within the budget on every run, the bound is on the probability that it succeeds, where success for the adversary
means that signing fails or takes too many calls of `π`.

### Correctness

In the correctness game, the adversary calls `π` and `π⁻¹` and then chooses a seed and a message. The game generates
the key pair from that seed, signs the message, and verifies the signature. Signing fails if the signer returns no
signature or the verifier rejects the one it returns.

- **What is counted and charged.** Only the adversary's own calls of `π` and `π⁻¹`. The calls of key generation, of
  the signer and of the verifier are not charged to the adversary.
- **The bound.** `Correct` takes a function `failure` in place of a number of bits: for every adversary and every
  `q ≥ 1`, the probability that signing fails and the adversary made at most `q` calls is at most `failure q`.

`correctness` (`Statements/Correctness.lean`) proves this with `failure q = q² / 2^436`, for either profile. For
leanSPHINCS, a signature that the signer returns always verifies, so the bound is on the event that the signer
returns none. This happens when one of its searches, for the randomizer or for the counter of one of the three
WOTS+C signatures, reaches its limit of `2^32` attempts.

### The cost of signing

In the signing-cost game, the game samples a seed and generates the key pair from it. The adversary gets the public
key, can call `π`, `π⁻¹` and the signing oracle, and outputs a message. The game then signs that message and counts
the signer's calls of `π` for it. Signing is within `calls` if the signer returns a signature and makes at most
`calls` calls.

- **What is counted and charged.** There are two budgets, and both are part of the event: `q` for the adversary's
  own calls of `π` and `π⁻¹`, and `maxSignings` for its signing requests. The signer's calls for those requests are
  not charged to the adversary.
- **The bound.** `SignsWithin` also takes a function `failure`: for every adversary and every `q`, the probability
  that signing is not within `calls`, while the adversary made at most `q` calls and at most `maxSignings` signing
  requests, is at most `failure q`.

`signingCostStandardUsers` and `signingCostAutomatedUsers` (`Statements/Costs.lean`) prove this with
`failure q = (q + 1) / 2^160`: within 355,857 calls after at most 130,687 signing requests for `standard`, and
within 365,904 calls after at most 33,981,680 signing requests for `automated`.

## BUFF properties not covered
We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. For instance, an attacker can
use a collision search to break MBS (one of the BUFF properties) with effort significantly below `2^100`. Applications
that need such properties must get them in another way, e.g., by applying the paper's BUFF transform.

## Quantum adversaries

[`Statements/QuantumSecurity.lean`](Statements/QuantumSecurity.lean) states single-user and multi-user
unforgeability theorems for [`Spec.scheme`](Scheme/Spec.lean) in the quantum random permutation
model (QRPM).

The [quantum SUF-CMA game](Model/Quantum/SufCma.lean) mirrors the [classical game](Model/SufCma.lean):
one uniform permutation `π` of the 1,600-bit Keccak state serves key generation, signing,
verification, and the adversary (for an ideal permutation, not Keccak-f[1600] itself), and each
of `numUsers` users samples its seed independently from `scheme.sampleSeed`. In each [permutation
round](Model/Quantum/RandomPermutationModel.lean) the adversary queries some number of slots in
parallel, with XOR response registers. The number of slots, the round's width, is chosen classically
and adaptively, and may differ from round to round. The direction (forward `π` or inverse `π⁻¹`) of
each slot can be chosen in superposition, independently of the other slots. Signing requests are
classical (every request counts, including repeats and `none`).

The width is classical because `q` limits the number of queries, which is the sum of the widths: it
must be a number of each run, to compare with `q`. A width in superposition would make the number of
queries a superposition, with no single count to compare. An attacker's circuit also has a definite
number of permutation gates in each layer, though it can pick the next layer after measuring. The
direction needs no such count. A quantum circuit can evaluate `π` or `π⁻¹` controlled on a qubit, so
letting the adversary choose the direction in superposition only gives it more power, and the
theorems are stronger for it.

All four quantum theorems use the mode `{.direct}`. They bound the probability that the adversary
wins within four limits.

* **Queries.** The game records the adversary's queries of `π` and `π⁻¹` under `.direct`, one for
  each slot of each round, so the count is the sum of the widths. Only these queries count toward
  `q`. It counts query slots, not quantum gates. The `1/2` guarantees require a bound on `q`
  specific to each theorem.
* **Depth.** The adversary makes at most `depth` rounds. The `1/2` guarantees require
  `depth ≤ 2^40`.
* **Total signing requests.** `maxTotalSignings = maxUsers · maxSignings` limits the signing
  requests across all users. The multi-user theorems allow enough requests for all `2^40` users to
  sign up to the limit for one key. The total stays the same even when fewer users participate.
  It is a cap on the total only: the adversary may request more than `maxSignings` signatures
  from some users and fewer from others. Only the forged user is held to `maxSignings` (next
  item): a forgery for a user that was asked for more than `maxSignings` signatures is outside
  the event the theorems bound.
* **Signing requests for the forged user.** Only this user has an individual cap of `maxSignings`.
  In the single-user theorems, both signing limits apply to exactly the same requests.

The game also counts the calls of `π` made by key generation for all users (`.keygen`), by the
signers across all requests (`.signer`) and by verification of the forgery (`.verifier`).
As in the classical game, the game records every kind of work, so that theorems in any counting
mode can be stated with the same `advantage` (for instance, one that also charges the adversary for
the signers' calls of `π`). Currently, all quantum theorems use the mode `{.direct}`, so these
calls are not part of the work that `q` limits.

The quantum theorems give a formula in `q` and `depth`, not a number of bits (`MODELING.md`, §4). No target level
for quantum adversaries, such as a NIST category, is stated. The game depends on definitions of VCVio and of the
packages it builds on, QuantumFoundations, PolyFun and Cslib; the docstrings of `Model/Quantum/` list them.
