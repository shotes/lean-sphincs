# The specification and the Python signer: property tests

Drivers `Property/Spec.lean`, `Property/Hash.lean` and `Property/Slow.lean`; oracles `oracle/spec.py`, `oracle/hash.py`, `oracle/fips202.py`.

This file was written before pull request #90, at the sizes of then; the drivers and the seeded faults at `34833cf` are in [34833cf.md](34833cf.md).

    cd tests/property
    lake exe hash-property 300
    lake exe spec-property 200
    lake exe slow-property

`formal/Scheme/Spec.lean` at `28e21de` is run over Keccak-f[1600]; `evm/sphincs.py` at `e9adf0e`, after pull request #80, is run on the hashes of hashlib and pycryptodome.
The tests of `formal/` run the specification's verifier on signatures that the Python made, and parts of its key generation on one key; they do not run its signer.

## What was tested

| Driver | Properties | Cases | Result |
| --- | --- | --- | --- |
| `hash-property` | 11: Keccak-256, SHAKE256, Keccak-f[1600], the tables, the padding, the calls of the permutation | 300 | pass |
| `spec-property` | 34: every function of the specification against the function of `sphincs.py`, and the cost model | 200 | pass |
| `slow-property` | 2: both signatures | 1 each | pass |

- Every function of the specification gave the bytes of the Python on every case, at lengths and numbers past the scheme's own.
- Four whole signatures of the specification's `sign`, at pruning heights 2 to 5, are the bytes of `sphincs.sign`.
- The calls of the permutation are those of `scripts/scheme.py`: key generation at heights 0 to 7, verification at 829 in 812 hashes, and a signature at `RND + tries * DIGEST + FORS_SIGN + LOWER_TREES + Σ ((c + 1) * ENCODING + WOTS_DERIVE + TARGET_SUM * STEP)` for the randomizers it tried and the three counters it took.
- The standard key and signature of `formal/Tests/Spec.lean`, and the parts of them it names, are what `sphincs.py` makes today.
- A key of the specification at `b = 10`, its 2,047 kept nodes and 8 surrogates, and a signature of that key are the bytes of `sphincs.py`, at the calls of `scripts/scheme.py` (`slow-property`).
- A full signature at the automated profile agrees part by part with
  `Spec.sign` on a synthetic key whose top nodes are numbered.

No disagreement was found between the specification and the Python on the bytes of a key or of a signature.
They differ on one input since pull request #80: a seed that is not 32 bytes makes a key in the specification, and `sphincs.keygen` refuses it.

`hash-property` covers Keccak-256 and SHAKE256 at every length of message and of output, the lengths around a block drawn often; SHAKE256 at the four reads of the scheme, of 50, 144, 648 and 18,432 bytes; Keccak-f[1600] on any state; every round constant, rotation and lane index against the formulas of FIPS 202; the padding at any first byte below `0x80`; the calls of the permutation of each hash.

Each row of `spec-property` is one function of the specification, on generated arguments, against the function of the same name in `sphincs.py`:

| Property | Functions | Arguments beyond the scheme's own |
| --- | --- | --- |
| be, toNat, chunks | `be`, `toNat`, `chunks` | a number past its width |
| an address | `adrs` | each field past its width |
| the tweakable hash | `th` | any lengths, the ends of a block |
| the secrets of one read | `secrets` | any count, none |
| a tree, and the climb from each leaf | `merkle`, `climb`, `treeNode`, `forsNode` | heights 0 to 6 |
| the climb from any index | `climb` | an index past the tree |
| a chain | `chain` | any two steps |
| the digits | `digits` | any lengths |
| a one-time key | `wotsSecrets`, `wotsPk` | any address |
| the search of a counter | `wotsCounter` | any start, any number of attempts; from 0, against the search of `sphincs.wots_sign` stopped at that number |
| a one-time key whose least counter is 0, 1 or 2 | `wotsCounter`, `wotsSign` | a value whose least counter is 0, 1 or 2, found by the oracle; the search stopped at that counter and at the one after |
| a one-time signature | `wotsSign`, `wotsPkFromSig` | a bit flipped, a signature cut short |
| the one-time key from any bytes | `wotsPkFromSig` | a counter ground to 339, 340 or 341, fewer chain values |
| a FORS signature | `forsSign`, `forsPkFromSig` | one tree or two |
| the FORS key from any bytes | `forsPkFromSig` | any number of indices and of openings |
| the digest, the position | `digest`, `position` | any lengths |
| key generation | `keygen` | pruning heights 0 to 7 |
| the two profiles | `Profile.b`, `Profile.limit` | |
| the first read of key generation | the first line of `keygen` | `b = 10` and `b = 18`; any other `b`, which `sphincs.keygen` refuses |
| a seed of another length | the first line of `keygen` | 0 to 80 bytes: the specification reads it, `sphincs.keygen` refuses it |
| the search of a randomizer | `randomizer` | any start, across the wrap at `2^144`, any number of attempts |
| the search of a randomizer at an edge | `randomizer` | a start whose top leaf is `2^b - 1` or `2^b`, found by the oracle, for `b` from 0 to 18 |
| the randomizer of a signature | the first lines of `sign` | a key that keeps `2^13` to `2^18` top leaves |
| the search inside `sphincs.sign` | `randomizer` | a first randomizer 1 to 4 below `2^144` |
| the top path of a signature | the last lines of `signLayer` | `b = 10` and `b = 18`, a key whose nodes are numbered |
| a message of another length | `sign` | 0 to 80 bytes |
| one layer of a signature | `signLayer`, `verifyLayer` | |
| the verifier | `verify` | parts a byte shorter or longer, any bytes, a layer signed at a digit sum of 339 or 341, the last bit of the top path flipped |
| a part of another length | `verify` | a key, a message or a signature that is empty, cut, or twice as long; several at once |
| a whole signature | `keygen`, `sign`, `verify` | pruning heights 2 to 5 |
| the known answers of `formal/Tests/Spec.lean` | | the standard key and signature, made again by `sphincs.py` |

- The calls of the permutation are counted in each, and held to `scripts/scheme.py`: `STEP`, `LEAF`, `FORS_SIGN`, `LOWER_TREES`, `keygen(b)`, `keygen_calls(b)`, `state_bytes(b)`, `VERIFY`, `VERIFY_CALLS`.
- A signature refused at the digit sum of a layer costs the specification the layers below and one hash more, no chain of that layer; one refused at the root costs `VERIFY`.
- A whole signature of the specification takes about 80 seconds, nearly all of it the sixteen SHAKE256 reads of 18,432 bytes at 5 seconds each, so a run makes few: two at 100 cases.
- Key generation at `b = 10` takes 40 seconds and runs in `slow-property`; at `b = 18` it would take nearly three hours and is not run. Its cost at any height is the model's at heights 0 to 7, which is the same formula.
- What the two profiles have that the heights 0 to 7 do not is run without a key:
  - The first read of `keygen`, which gives `P` and `prf`, is its first call of the permutation: the specification is run to that call and no further.
  - `sphincs.keygen` is run as it stands, and stopped at its first one-time key. The keys of the other properties are made around its check that `b` is a profile.
  - `sphincs.sign` takes a key made by hand. Its search of a randomizer does not read the kept nodes, and its top path is read from them: a key whose nodes are numbered shows which it took.
- The two searches of the Python stop at `sphincs.ATTEMPTS`, which they read at the call. The oracle sets it for one call, so `sphincs.randomizer` and the search of `sphincs.wots_sign` are held to the specification at any number of attempts, the answer `None` included.

## Findings

### 1. No vector takes the first randomizer, and none is of the automated profile

Reported as issue #89 on 2026-12-11; pull request #94 adds a vector that takes `R0`. On `e9adf0e` the four changes named here pass `scripts/check.py`.

- Where: `evm/gen.py`, the vectors; `formal/Tests/Spec.lean`, the known answers of the randomizer.
- `sign` tries `R0`, `R0 + 1`, … and takes the first whose top leaf is kept. For standard users that is one try in 256 on average, so a vector takes `R0` itself once in 256.
- None does. The standard vector of `formal/Tests/Spec.lean` takes `R0 + 52`, and says so: `toNat R = toNat R0 + 52`.
- A signer that starts at `R0 + 1` makes every vector of the repository, byte for byte.

      # In sign of evm/sphincs.py.  The last argument had no "+ 1".
      selected = randomizer(P, root, b, m, int.from_bytes(o[:N], "big") + 1)
      $ python3 scripts/check.py            # ok: no generated file changes.
      $ python3 -m unittest discover -s evm
      OK
      $ (cd evm && forge test)
      36 tests passed, 0 failed

  The unit tests are those of pull request #80. They fail the same slip made in the loop of `randomizer`, started at 1, and pass it at the call.

- For automated users every top leaf is kept, so `R0` is always the randomizer: that signer would differ from the specification's on every signature. No vector is of that profile.
- Here: `the randomizer of a signature of sphincs.py` fails on the first case.

      ✗ the randomizer of a signature of sphincs.py failed after 1 test and 70 shrinks.
          forAll 18
          === failed
            lhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 235]
            rhs: some [25, 6, 120, 156, 177, 209, 15, 46, 102, 182, 45, 114, 16, 31, 112, 48, 252, 236]

- The property gives `sphincs.sign` a key made by hand, which keeps `2^b` top leaves for `b` from 13 to 18 and has no kept subtree; the search does not read it.
- Low in severity: such a signer still makes signatures that verify. It is a hole of the kind of issues #55 and #56.
- A test: a message whose `R0` lands in the kept leaves of the standard key, found in some 256 tries of the digest, as one more vector of `evm/gen.py` and one more `#guard` of `formal/Tests/Spec.lean`. Pull request #94 is the vector: with it `scripts/check.py` stops on the change above.
- Three more changes of one line pass the same checks, each at the automated profile: P9, P11 and P12 of the seeded faults below.

### 2. A complete automated signature was not compared

This is a seeded coverage fault, not a defect in the repository's signer.
In `evm/sphincs.py`, immediately after `fors_sign` in `sign`, I inserted:

```python
if b == AUTOMATED:
    M = bytes(N)
```

This replaces the FORS key that layer 0 should sign only for the automated
profile. It leaves the randomizer, signature length, and numbered top path
unchanged. Those are the parts the existing automated-profile properties
read. The whole-signature properties used smaller keys or the standard
profile.

With this fault in place, all five drivers exited 0 at their default
counts. `hash-property` printed 11 passes; `gate-property` printed one
pass and its four expected finding failures; `spec-property` printed 31
passes; `evm-property` printed 14 passes; and the old `slow-property`
printed one standard-profile pass. In particular, the existing spec
driver printed that both the automated randomizer and top path passed
50 or 100 tests. These results establish the gap for this fault, not
general absence of automated-profile checks.

The fault also passed the repository's checks when run with the README's
Python environment. `tests/property/.venv/bin/python scripts/check.py`
printed `ok: the generated files are current, evm/gas.json measures this
verifier, formal/ is the tree built last`. The escalated `forge test`
run printed `36 tests passed, 0 failed`, and the Python unit suite printed
`Ran 7 tests` and `OK`. The first sandboxed `forge test` attempt crashed
during macOS proxy setup; the escalated retry completed. The fault changed
no generated file or committed vector.

The new `slow-property` case asks `sphincs.sign` for a full signature of
a synthetic automated key and compares every signature part with
`Spec.sign`. The key has numbered top siblings, so it avoids the hours
needed to build a genuine automated key. With the fault, the property
failed after one test and zero shrinks:

```text
the one-time signature of layer 0 differs from Spec.sign
```

After removing the fault, the same selected property exited 0 and printed
`passed 1 test` and `100.0% the automated profile, at least 100%`. It uses
`withCoverFrom 1`, so the minimum was asked on that run. Shrinking was
disabled for this slow oracle. This comparison does not claim that a
signature from the synthetic key verifies against a genuine public key.

## Seeded faults

Each fault was put in alone, the checks run, and the fault taken out.

### In `evm/sphincs.py`

"Upstream" is `scripts/check.py`, then `scripts/check.py --write` and `forge test`.
P1 and P7 to P12 were seeded again on `e9adf0e`, since pull request #80 rewrote the lines of most; there "Upstream" is `scripts/check.py` and the unit tests of `evm/test_sphincs.py`, which neither it nor the README runs.

| | Fault | Upstream | `spec-property` |
| --- | --- | --- | --- |
| P1 | the signer takes the second counter whose digits sum to the target | caught: an assertion of `evm/gen.py`, and two unit tests | fails: the search of a counter; a one-time signature; one layer of a signature; a whole signature |
| P2 | the secrets of a FORS tree are read at the address of tree `c`, not of its first leaf | stale vectors; written again, 36 tests pass | fails: a FORS signature; a whole signature |
| P3 | the secrets do not depend on the seed | stale vectors; written again, 36 tests pass | fails: the secrets of one read, and six more |
| P4 | the first randomizer does not depend on the secret `prf` | stale vectors; written again, 36 tests pass | fails: a whole signature |
| P5 | the surrogates are read at the address of the keys | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P6 | the profile does not enter the key derivation | stale vectors; written again, 36 tests pass | fails: key generation; one layer of a signature; a whole signature |
| P7 | the search of a randomizer starts one after the first | passes, nothing is stale; in the loop of `randomizer`, three unit tests fail | fails: the randomizer of a signature of `sphincs.py` (finding 1); the search inside `sphincs.sign`; in the loop, the search of a randomizer too |

- For P2 to P6 `scripts/check.py` says that `evm/test/LeanSphincs.t.sol` is stale and to run `scripts/check.py --write`; after that and `evm/gen.py --measure` nothing fails. It says that the signer changed, not that it left the specification.
- With P3 every secret of a key is a function of its public parameter `P`.
- P7 passed a first run of `spec-property`: the search of the Python was inside its `sign`, and the property that compared the searches ran a copy of those lines in the oracle. The property of finding 1 was added for it. The search is now `sphincs.randomizer`, which that property runs.

Five more, each of one line, in what the driver did not run of `sphincs.py`:

| | Fault | Upstream | `spec-property` |
| --- | --- | --- | --- |
| P8 | the search of a randomizer does not wrap at `2^144` | passes `scripts/check.py`; a unit test fails | fails: the search of a randomizer; the search inside `sphincs.sign`, across the wrap |
| P9 | the profile enters the key derivation modulo 16 | passes, nothing is stale | fails: the first read of key generation at the two profiles |
| P10 | `sign` takes a message of any length | passes `scripts/check.py`; a unit test fails | fails: a message of another length is refused by both signers |
| P11 | `keygen` refuses the automated profile | passes, nothing is stale | fails: the first read of key generation at the two profiles |
| P12 | the top path of a signature stops at 17 siblings | passes, nothing is stale | fails: the top path of a signature of `sphincs.py`, at the two profiles |

- The driver as it was could see none of them, and each property named was written for one.
- P8: the first randomizer of a signature is a hash, never near `2^144`, and the property on the wrap held the specification to the lines of the search repeated in the oracle.
- P10: nothing signed a message of another length.
- P9, P11 and P12 show at `b = 18` alone, and the keys of the drivers keep `2^7` leaves at most: 18 modulo 16 is 2, and the 18th sibling is the last. The oracle makes those keys around the check of `keygen`, so the check never ran.
- With P9 an automated key is derived as profile 2. With P11 there is no automated key. With P12 an automated signature is 5,628 bytes, and no verifier takes it. No vector is of that profile (finding 1), so the checks of the repository pass all three.

Two more, each of one line, at a value that a draw meets once in thousands.
They were seeded on `1d4be9d`, where `sphincs.py` is that of `e9adf0e`; "Upstream" is `scripts/check.py`, `forge test` and the unit tests of `evm/test_sphincs.py`.

| | Fault | Upstream | The drivers |
| --- | --- | --- | --- |
| P13 | `wots_sign` searches its counter from 1 | passes `scripts/check.py`, nothing is stale; 36 tests pass; three unit tests fail | every driver passes; fails: a one-time key whose least counter is 0, 1 or 2 |
| P14 | the search of a randomizer takes the top leaf `2^b` too | passes `scripts/check.py`, nothing is stale; two unit tests fail | fails: the verifier, and its cost; a whole signature; three properties of `evm-property`; the search of a randomizer at an edge of the kept leaves |

- P13 signs as the specification unless the least counter is 0, which it is for one value in 1,719. `the search of a counter` starts at 0 in a third of its cases, so it meets such a value once in some 5,200, and no vector has one.
- With P13 `spec-property` (32 properties), `evm-property` (14) and `slow-property` (1) passed at 100 cases. `a one-time key whose least counter is 0, 1 or 2` was written for it, and fails on its second case: the specification finds the counter 0 in one attempt, and `sphincs.wots_sign`, stopped at one attempt, finds none.
- P14 shows when a search meets the leaf `2^b` before a kept one: one search in `2^b + 1`. The drivers make keys of 1 to 128 top leaves, so it shows often there: on a signature that the specification refuses, or as an `IndexError` of the signer, which reads a sibling past the kept nodes. `the search of a randomizer at an edge of the kept leaves` fails on its first case.

### In `formal/Scheme/Spec.lean`

| | Fault | `spec-property` | `evm-property` |
| --- | --- | --- | --- |
| L1 | the secrets of a FORS tree are read at the address of tree `c` | fails: a FORS signature; a whole signature | passes |
| L2 | a surrogate is hashed one level lower | fails: key generation; a whole signature | passes |
| L3 | the secrets do not depend on the seed | fails: the secrets of one read, and six more | passes |
| L4 | the surrogates of the top path are in the other order | fails: a whole signature | passes |
| L5 | the first randomizer does not depend on the secret `prf` | fails: a whole signature | passes |
| L6 | a digit sum above the target is taken | fails: the one-time key read from any bytes | fails: the vectors; the verifier answers as the specification |
| L7 | the leaf of the bottom tree is 4 bits of the digest | fails: the digest; the search of a randomizer; the verifier | fails: the vectors; the verifier answers as the specification |
| L8 | every level of a climb reads the lowest bit of the index | fails: a FORS signature, and four more | fails: the vectors; the verifier answers as the specification |
| L9 | the signer starts its counters at 1 | fails: a one-time signature; a whole signature | passes |

- L1 to L5 and L9 are faults of the signer and of key generation, which the EVM driver does not run.
- L6 passed a first run of `spec-property` at 20 cases: a counter whose digits sum to more than the target is one in two hundred. `the one-time key read from any bytes` now grinds a counter to 339 and to 341 as well as to 340, and fails on the first case.
- L4 and L5 are seen only by a whole signature, which takes 80 seconds: a run of 100 cases makes two.

Four more, each of one line:

| | Fault | `spec-property` |
| --- | --- | --- |
| L10 | the profile enters the key derivation modulo 8 | fails: the first read of key generation at the two profiles |
| L11 | `sign` takes a message of any length | fails: a message of another length is refused by both signers |
| L12 | `verify` takes an empty message | fails: a part of another length is refused before any call |
| L13 | the automated profile keeps `2^17` top leaves | fails: the two profiles; the first read of key generation at the two profiles |

- The driver as it was could see none of them: key generation ran at heights 0 to 7, where `b` modulo 8 is `b`; nothing gave `sign` a message of another length, or `verify` an empty one; nothing read `Profile.b`.
- They were not run against `evm-property`, nor against the build of `formal/`.

One more, of one line, seeded on `1d4be9d`:

| | Fault | The drivers | `lake build` |
| --- | --- | --- | --- |
| L14 | the search of a randomizer takes the top leaf `2^b` too | every driver passes; fails: the search of a randomizer at an edge of the kept leaves | fails: `Proof/Spec/LiftSpec.lean`, at `lifts_randomizer` |

- With L14 `spec-property` (32 properties), `evm-property` (14) and `slow-property` (1) passed at 100 cases.
- Of the signatures that the specification makes, a whole signature at heights 2 to 5 meets the leaf `2^b` before a kept one in about one case in ten, and a run of 100 cases makes two; the one of `slow-property`, at `b = 10`, once in 1,025. `the search of a randomizer` draws its start at random, and lands on the leaf `2^b` once in `2^18` tries.
- `the search of a randomizer at an edge of the kept leaves` was written for it, and failed within three cases on each of two runs. On one the specification took the leaf `2^15` for a key that keeps `2^15`, and `sphincs.randomizer` went on to the next.
- `lake build Proof.Spec.LiftSpec` fails on it ("Type mismatch"): `Proof/Spec/Twin.lean` repeats the text of the specification, and its search keeps `<`.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11.
Pull request #58 added a vector at a counter that is not the least; nothing there is about the randomizer.
Pull request #80, merged that day, made the search of a randomizer a function and tests it over mocks: a loop that starts at 1 fails there, and a `sign` that hands it `R0 + 1` passes.
