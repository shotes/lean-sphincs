# Property tests

Property tests of leanSPHINCS, written with [lean-hedgehog](https://github.com/hedgehogqa/lean-hedgehog).
A driver generates inputs, runs the Lean specification over Keccak-f[1600], and requires the same answer of the Python signer or the EVM verifier.

## Drivers

| Driver          | Holds                                                   | To                                                  | 100 cases  |
| --------------- | ------------------------------------------------------- | --------------------------------------------------- | ---------- |
| `hash-property` | `Scheme/Keccak.lean`, `Scheme/Shake.lean`               | hashlib, pycryptodome, FIPS 202                     | 8 s        |
| `spec-property` | each function of `Scheme/Spec.lean`, and its signer     | `evm/sphincs.py`; `scripts/scheme.py` for the costs | 6 min 20 s |
| `evm-property`  | the answer, the hash inputs and the gas of the verifier | `Spec.verify`, `evm/sphincs.py`, `evm/gas.json`     | 4 min 14 s |
| `gate-property` | the record `formal/BUILT`                               | a change of one file of `formal/`                   | 7 s        |

`slow-property` runs the key generation and the signer of `Scheme/Spec.lean` at the standard profile, `b = 10`, against the same two: one case, 1 min 40 s.
It also compares a complete automated-profile signature from `Spec.sign`
with `sphincs.sign` on a synthetic key whose top nodes are numbered. That
case does not build the automated key's 2^18 one-time keys.

## Start here

| Task                                | Read                                             |
| ----------------------------------- | ------------------------------------------------ |
| See what was tested, and what found | [findings/](findings/), one file per driver      |
| Read a property                     | [Property/](Property/), one file per driver      |
| See how a key or a call is drawn    | [Property/Evm/Call.lean](Property/Evm/Call.lean) |
| See where an answer comes from      | [oracle/](oracle/), one process per driver       |

This is a Lake package of its own. Nothing under `formal/`, `evm/` or `scripts/` is changed, and `formal/BUILT` is untouched.

## Run

```sh
(cd formal && lake exe cache get && lake build Scheme.Spec)  # once: Mathlib's files, and the scheme
(cd evm && forge build)                                      # once: the bytecode of the verifier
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

A report gives the share of each kind of case. The minimums of those shares are asked from 300 cases on: 200 of `spec-property`, 100 sequences of the scenario. A property that runs a part of the cases is asked from the tests it runs at that number. A shorter run prints the number: "at least 3%, asked from 300 tests".

## Findings

| # | Finding                                                                                         | State                               |
| - | ----------------------------------------------------------------------------------------------- | ----------------------------------- |
| 1 | A refused call could use more gas and hashes than the stated worst case                         | fixed upstream by #67               |
| 2 | The Foundry test never varied the encoding of a call: three wrong verifiers passed its 36 tests | fixed upstream by #72               |
| 3 | No vector takes the first randomizer, and none is of the automated profile                      | stands: issue #89, pull request #94 |
| 4 | `formal/BUILT` does not cover the lakefile, the toolchain or the manifest                       | stands                              |
| 5 | `formal/BUILT` is taken over the sources joined end to end, without their names                 | stands                              |

Findings 4 and 5 are properties in a group that must fail: the driver fails when one passes. Finding 3 is a seeded fault that the checks of the repository pass.
So was finding 2, until #72: each of its three verifiers now fails ten of the 36 tests.
Finding 6 is a complete automated-profile signature comparison. It is
covered by `slow-property` and described in [findings/spec.md](findings/spec.md).
The earlier 44 seeded faults are caught at 100 cases. One more fault in
automated-profile signing passed all five drivers before the new slow
property was added. It also passed `scripts/check.py`, 36 Foundry tests,
and seven Python unit tests. The new property failed on it after one
case and passed after the fault was removed. The spec finding records
the fault and the exact outputs.
Three more were seeded since, each of one line: P13, P14 and L14 of [findings/spec.md](findings/spec.md).
Two passed every driver, since each shows on one value in thousands: `wots_sign` that searches its counter from 1, and a search of a randomizer in the specification that takes the top leaf `2^b` too.
`a one-time key whose least counter is 0, 1 or 2` and `the search of a randomizer at an edge of the kept leaves` fail on them within three cases, and pass without them.
The checks of the repository catch both: three unit tests of `evm/test_sphincs.py` fail on the first, and `lake build` fails at `Proof/Spec/LiftSpec.lean` on the second.
No disagreement was found between the three on what a signature is.

## Not covered

Full key generation and end-to-end signing with a genuine automated key
at `b = 18` remain untested because key generation takes hours. The new
slow property compares `Spec.sign` and `sphincs.sign` at `b = 18` using
a synthetic key. The searches of the signer past a few thousand attempts,
`evm/gen.py` at other parameters, and the proofs remain outside this suite.
