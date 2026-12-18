# Property tests

Property tests of leanSPHINCS, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).
A driver generates inputs, runs the Lean specification over Keccak-f[1600], and requires the same answer of the Python signer or the EVM verifier.

The branch `lean-hedgehog-properties` holds every property of the suite, and follows upstream `main`: each new
commit of upstream is merged, the suite is run on it, and what changed is recorded (see [Following
upstream](#following-upstream)). The last commit run is `8cc0d76`: [findings/8cc0d76.md](findings/8cc0d76.md).

## Drivers

| Driver          | Holds                                                   | To                                                  | 100 cases  |
| --------------- | ------------------------------------------------------- | --------------------------------------------------- | ---------- |
| `hash-property` | `Scheme/Keccak.lean`, `Scheme/Shake.lean`               | hashlib, pycryptodome, FIPS 202                     | 19 s       |
| `spec-property` | each function of `Scheme/Spec.lean`, and its signer     | `evm/sphincs.py`; `scripts/scheme.py` for the costs | 15 min     |
| `evm-property`  | the answer, the hash inputs and the gas of the verifier | `Spec.verify`, `evm/sphincs.py`, the stated gas     | 9 min 32 s |
| `gate-property` | the record `formal/BUILT`                               | a change of one file of `formal/`                   | 13 s       |

`gate-property` is not run since #129 removed `formal/BUILT`; it is kept for the commits before.

`slow-property` runs the key generation and the signer of `Scheme/Spec.lean` at the standard profile, `b = 10`, against the same two: one case.
It also compares a complete automated-profile signature from `Spec.sign`
with `sphincs.sign` on a synthetic key whose top nodes are numbered. That
case does not build the automated key's 2^20 one-time keys. Both take 5 min.

The times are those of `34833cf`, at the sizes of #90, on a machine that ran other jobs: [findings/34833cf.md](findings/34833cf.md).

## Start here

| Task                                | Read                                             |
| ----------------------------------- | ------------------------------------------------ |
| See what was tested, and what found | [findings/](findings/), one file per driver      |
| See what changed with #90           | [findings/34833cf.md](findings/34833cf.md)       |
| See what changed with #120          | [findings/pr120-d3be70e.md](findings/pr120-d3be70e.md) |
| See the verifier as merged          | [findings/d06a1ad.md](findings/d06a1ad.md)       |
| See the verifier after #128         | [findings/aa96d6b.md](findings/aa96d6b.md)       |
| See the last commit that was run    | [findings/8cc0d76.md](findings/8cc0d76.md)       |
| Run the suite on a new commit       | [Following upstream](#following-upstream)        |
| Read a property                     | [Property/](Property/), one file per driver      |
| See how a key or a call is drawn    | [Property/Evm/Call.lean](Property/Evm/Call.lean) |
| See where an answer comes from      | [oracle/](oracle/), one process per driver       |

This is a Lake package of its own. Nothing under `formal/`, `evm/` or `scripts/` is changed.

## Run

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)  # once: Mathlib's files, and the scheme
(cd evm && make check)                                       # once: evm/bytecode is the assembly's (geas v0.3.3)
cd tests/property
python3 -m venv .venv
.venv/bin/pip install -r oracle/requirements.txt
.venv/bin/pip install --no-deps ethereum-execution==2.20.0
lake exe hash-property                                       # 100 cases of each property
lake exe spec-property
lake exe evm-property
lake exe gate-property
lake exe evm-property 300                                    # another number of cases
lake exe slow-property  # both profile signatures
```

| Variable                       | Effect                                                    |
| ------------------------------ | --------------------------------------------------------- |
| `HEDGEHOG_ONLY`                | run the properties whose names hold one of these parts    |
| `HEDGEHOG_RECHECK`             | run again the one case that a failure report names        |
| `HEDGEHOG_SHRINK_TRIES`        | the shrinks a failing property may try, 0 for none        |
| `MADHOUSE=1`                   | run the scenario of `evm-property` as random sequences    |
| `LEANSPHINCS_VERIFIER_RUNTIME` | a file of runtime bytecode to run in the verifier's place |
| `LEANSPHINCS_ANVIL`            | the anvil of Foundry that `evm-property` asks revm through |

A report gives the share of each kind of case. The minimums of those shares are asked from 300 cases on: 200 of `spec-property`, 100 sequences of the scenario. A property that runs a part of the cases is asked from the tests it runs at that number. A shorter run prints the number: "at least 3%, asked from 300 tests".

## Findings

| #  | Finding                                                                                         | State                               |
| -- | ----------------------------------------------------------------------------------------------- | ----------------------------------- |
| 1  | A refused call could use more gas and hashes than the stated worst case                         | fixed upstream by #67               |
| 2  | The Foundry test never varied the encoding of a call: three wrong verifiers passed its 36 tests | fixed upstream by #72               |
| 3  | No vector takes the first randomizer, and none is of the automated profile                      | a Python test since #94; issue #89  |
| 4  | `formal/BUILT` does not cover the lakefile, the toolchain or the manifest                       | closed: #129 removed the record     |
| 5  | `formal/BUILT` is taken over the sources joined end to end, without their names                 | closed: #129 removed the record     |
| 6  | No driver compared a whole signature of the automated profile                                   | covered here by `slow-property`     |
| 7  | No check holds the number of attempts of `sphincs.py`'s searches to the specification's         | stands; covered here                |
| 8  | No check makes an automated key with `sphincs.keygen`                                           | stands; covered here                |
| 9  | No check gives `sphincs.verify` a signature of a message of another length                      | stands; covered here                |
| 10 | No check holds `sphincs.verify` to refuse a part of another length before it hashes             | stands; covered here                |

Findings 4 and 5 were properties in a group that must fail, until #129: the driver fails when one passes. Findings 3, 6, 7, 8, 9 and 10 are seeded faults that the checks of the repository pass.
So was finding 2, until #72: each of its three verifiers now fails ten of the 38 tests.
Finding 6 is in [findings/spec.md](findings/spec.md); findings 7 to 10 are in [findings/34833cf.md](findings/34833cf.md).

At `34833cf` the 48 seeded faults of [findings/spec.md](findings/spec.md) and [findings/evm.md](findings/evm.md), written again for the sizes of #90, are each caught by a driver at 100 cases.
Among them are P13 and L14, each at a value that a draw meets once in thousands, which passed every driver at `1d4be9d`: `a one-time key whose least counter is 0, 1 or 2` and `the search of a randomizer at an edge of the kept leaves` fail them. The checks of the repository catch both, as they did: a unit test fails on the first, and `lake build Proof.Spec.LiftSpec` on the second.
Findings 7 and 8 were found there. Each is a constant of `sphincs.py` that the oracle sets for the call, so that no property read the value itself: the number of attempts of the searches, and the names of the two profiles in `sphincs.keygen`.
A fault of one line in each passed every driver and the checks of the repository; `the parameters of the specification are those of sphincs.py` and `sphincs.keygen reads b, not the names of the two profiles` fail them on the first case, and pass without them.
A sweep of 257 one-line mutants of `sphincs.py`, screened and sampled through the drivers, found no other gap but one that it took for the same function, and that a sweep of swaps found again: finding 9.
Without its check of the length of the message, `sphincs.verify` takes a signature of a message of another length, which no signer of the repository makes; `a signature of a message of another length is refused by both verifiers` fails it.
Without its check of the length of the key, it hashes the parts before it refuses them at the root, and changes no answer: finding 10. `a part of another length is refused before any call` now holds `sphincs.verify` to no call of Keccak-256, as the specification makes none.
A sweep of 474 of the verifier found two that `evm-property` passed and `forge test` fails, each a shift of the check of the bytes that must be zero one bit too long; `each bit that must be zero, set alone, is refused` fails them.
A sweep of 437 of the specification found none that a property could close: the three that every driver passes change key generation at heights 19 and 20 alone, and `lake build Proof.Spec.LiftSpec` fails them.
Sweeps of swaps, of arguments, operands and names, 1,322 in `sphincs.py` and 126 in the verifier, found findings 9 and 10 and no other gap.
No disagreement was found between the three on what a signature is.

At `27c690a`, a verifier guard fault could hash an invalid-length public key
or message, then return `false`. The old length property, `scripts/check.py`,
seven Python unit tests and 38 Forge tests passed the fault. The new property
`an invalid length makes Python hash nothing` failed after one case and zero
shrinks, and passed 100 cases after restoring the guard. Its six boundary
classes all met their 5% minimum. See
[findings/27c690a.md](findings/27c690a.md).
The property also passed 100 cases under Python `-O`, with all six minima.
All five previous drivers also exited 0 on the fault: 11 hash, 36 spec,
15 EVM and two slow properties passed, and the gate had its four expected
failures. Every printed coverage minimum in those runs was enforced and met.

## Following upstream

When upstream `main` moves, the suite is run on the new commit before anything else is changed:

1. Merge it: `git fetch upstream && git merge upstream/main`. Outside `tests/` the tree is then upstream's;
   `git diff upstream/main -- . ':!tests'` prints nothing.
2. Build: `lake build Scheme.Spec` in `formal/`, `make check` in `evm/` (geas v0.3.3 assembles the committed
   bytecode byte for byte), and `lake build hash-property spec-property slow-property evm-property` here.
3. Run the checks of the repository (`make test` in `evm/`, `scripts/check.py`, the Python tests), then the drivers
   at their sizes: `hash-property 300`, `spec-property 200`, `slow-property`, `evm-property 300` and
   `MADHOUSE=1 HEDGEHOG_ONLY='what the keys' evm-property 100`.
4. A property that fails is either a disagreement, which is a finding and stays failing until upstream answers, or
   a change of what upstream states (its READMEs, its tests, the parameters of `formal/Scheme/Spec.lean`).
   A change is ported: the property is held to the new statement, and its commit names the pull request.
5. Each property that a port changed, and each one added, is run on a seeded fault that it must fail: the old
   behavior, or a fault of one line where the change acts. It must pass again once the fault is gone.
6. Record the commit in `findings/<commit>.md`: what changed upstream, what was ported, the runs and the seeded
   faults. Link it above, under "the last commit that was run".

A property found anywhere else (another branch, a pull request, a fork) is brought here, run on the commit, and
listed in that record with where it came from.

## Not covered

Full key generation and end-to-end signing with a genuine automated key
at `b = 20` remain untested because key generation takes hours. The
slow property compares `Spec.sign` and `sphincs.sign` at `b = 20` using
a synthetic key. So a change to `Spec.keygen` at `b = 19` or `b = 20`
alone passes every driver; `lake build Proof.Spec.LiftSpec` fails the
three of the sweep. The searches of the signer past a few thousand
attempts, `evm/gen.py` at other parameters, and the proofs remain
outside this suite.
