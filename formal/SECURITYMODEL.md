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
  through calls. It gives no bound for an attack that uses the structure of Keccak-f, or precomputation on it. The
  last section, [Keccak-f[1600] in place of the random permutation](#keccak-f1600-in-place-of-the-random-permutation),
  says what this leaves out.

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
  is at most `q / 2^k`.

`seedRecoveryStandardUsers` and `seedRecoveryAutomatedUsers` give 236 bits for either profile.

The notion is there for a future in which 159 bits of unforgeability are no longer enough. A user could then prove
knowledge of a seed for its public key with a non-interactive argument of knowledge (a proof of seed), and the
security of that proof reduces to this game: the statement is the public key, and a witness is any seed from which
key generation gives it. We do not formalize proofs of seed or arguments of knowledge; the game is what such a
construction would rely on.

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

## Keccak-f[1600] in place of the random permutation

The theorems are for a random permutation `π`. The scheme is used with `π` = Keccak-f[1600], the permutation of
24 rounds. Every hash of the scheme is a sponge over it: Keccak-256, which is KECCAK[c = 512] with a rate of 136
bytes, and SHAKE256, which has the same capacity. The tweakable hash `th` keeps the first 20 bytes of a Keccak-256
output, so its outputs have 160 bits. Its inputs have fixed lengths: `P ‖ adrs ‖ x` is 62 bytes for a chain step or
a FORS leaf, 66 for the digits of a WOTS+C signature, 82 for a tree node, 382 for the FORS roots and 842 for a WOTS+C
public key. Of these bytes, only `x` (and the counter of the digits) can be chosen: 20, 24 or 40 bytes, except for
the FORS roots (340 bytes) and the WOTS+C public key (800 bytes). `verify` rejects a public key, a message or a
signature of any other length.

### Precomputation

The theorems, classical and quantum, are for an adversary that is fixed before `π` is chosen and gets no
information about `π` other than through its calls (the advantages of `Model/SufCma.lean` and
`Model/Quantum/SufCma.lean` are averages over `π` for a given adversary). Keccak-f[1600] is one fixed, public
permutation, so a real adversary can compute with it before it sees any key, and keep the results. Such
precomputation is outside the theorems. Bounds proven for a random permutation can be far from the right ones for
an adversary with precomputation (Coretti, Dodis and Guo,
[*Non-Uniform Bounds in the Random-Permutation, Ideal-Cipher, and Generic-Group Models*](https://eprint.iacr.org/2018/226),
Crypto 2018). Every tweakable hash, the digest and the randomizer of the scheme include the 160-bit `P` of the
key, which key generation derives from the seed. `P` acts as a salt, the usual defence against precomputation. No
theorem states a bound for an adversary with precomputation.

### Cryptanalysis of Keccak

The Keccak team lists the third-party cryptanalysis of Keccak (<https://keccak.team/third_party.html>) and runs a
contest on instances of capacity 160 (<https://keccak.team/crunchy_contest.html>). By the listing, the best
results by number of rounds are as follows.

| Property | Classical | Quantum |
|---|---|---|
| Collision | 6 rounds: SHAKE128 (Guo et al., Asiacrypt 2022), SHAKE256 (Zhang, Hou and Liu, Crypto 2024) | 6 rounds: SHAKE128, SHA3-224 and SHA3-256 (Guo et al., Asiacrypt 2022) |
| Preimage | 5 rounds, for example Keccak[r = 1088, c = 512] at about `2^230` (Lin et al., DCC 2025) | 4 rounds: outputs of 224 to 512 bits (Wang et al., 2022) |
| Second preimage | 6 to 8 rounds, a gain of a factor of at most 50 at a large cost in memory (Bernstein, 2010) | |
| Distinguisher on the permutation | 16 rounds (Suryawanshi et al., DCC 2025); zero-sums on all 24 rounds at about `2^1573` | |

The contest's solved challenges reach 6 rounds for a collision and 5 rounds for a preimage. No listed collision or
preimage attack reaches 7 rounds. The best 4-round preimage attack on Keccak[r = 1088, c = 512] costs about
`2^214`.

None of these results is for the instance of the scheme, Keccak[r = 1088, c = 512] with the output truncated to
160 bits and inputs of fixed, short lengths. The listed results for capacity 512 are for Keccak-256, SHA3-256 and
SHAKE256, not for a 160-bit output; the contest instances have a 160-bit output but capacity 160. So the margin
for the scheme's instance is inferred from results on other instances. The 4- and 5-round preimage attacks on
Keccak[r = 1088, c = 512] cost more than `2^160`, the generic cost of a preimage of a 160-bit output; whether their
techniques do better on a 160-bit target has not been analysed.

The random permutation model does not capture the structure of Keccak-f: that it is one fixed, public permutation,
that its round function is quadratic, and the zero-sum distinguishers on all 24 rounds. These distinguishers are
not known to affect the security of the hash functions.

### Secret inputs to Keccak-256

Key generation derives `P` and the randomizer key `prf` from the seed with SHAKE256, and the WOTS+C and FORS secrets
and the surrogates are SHAKE256 outputs too. These secrets are then hashed with Keccak-256: each WOTS+C chain starts
from a secret, each FORS leaf is the hash of a secret, and the first randomizer of a signature is
`Keccak-256(prf ‖ P ‖ FRAME ‖ m)`. Almost all the hashing of the signer that depends on its secrets is Keccak-256.
A signer that protects its hashing against side channels must protect Keccak-256, not only SHAKE256. The digest of
a message uses 200 bits of an untruncated Keccak-256 output: 170 bits for the FORS indices and 30 bits for the
index of the hypertree leaf.

### The randomizer key

The secrecy of `prf` is needed for the proven security level. An adversary that knows `prf` (with the public `P`
and `root`) can compute the signer's randomizer, and so the digest, of any message without asking for its
signature. It can choose one leaf of the hypertree and ask only for signatures of messages that the signer would
sign with that leaf, so all of them reveal secrets of the same 17 FORS trees. It then searches for a message and a
randomizer of its own whose digest gives the same leaf and only revealed FORS secrets, and copies the hypertree
part of an earlier signature. Each message on the chosen leaf costs about `2^30` hash calls to find, and after `r`
such signatures the search costs about `2^30 / (1 − (1 − 2^−10)^r)^17` hash calls. The total is smallest near
`r = 1,375` signing requests, at about `2^40.6` hash calls, well within the signing limit of either profile. This
is an estimate in calls of the digest, not an attack run at the real parameters. So an implementation must protect
`prf` like the seed. The deterministic variant of SLH-DSA has the same structure: its randomizer depends only on
`SK.prf`, `PK.seed` and the message. In its hedged variant, the randomizer also depends on fresh randomness.
