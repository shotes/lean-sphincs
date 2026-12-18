# Main `aa96d6b`

Three pull requests after `d06a1ad`, which [d06a1ad.md](d06a1ad.md) records.

- **#128** asks for call data of exactly 7,108 bytes. A signature cut in its padding, or followed by more, was
  accepted and now reverts. The runtime is 10,487 bytes, code hash as `evm/src/LeanSphincs.sol` states it.
- **#129** removes `formal/BUILT` and `scripts/check.py --built`. `gate-property` held that record to a change of
  one file, and findings 4 and 5 were that it missed some: there is no record left to hold, so the driver is not
  run, and the two findings are closed by the removal. The driver and `oracle/gate.py` are still in the suite and
  no longer start.
- **#94** adds a Python test of a signature at the first randomizer (finding 3). The vectors of the Foundry test
  are the same ten.

## What changed in the suite

`verdictOf` has one more verdict: the three lengths and the offsets of `abi.encodeCall` at another size revert.
`a valid call at every other size reverts` takes the place of the property that accepted the call from 7,096
bytes on, and no call data but `abi.encodeCall`'s may hold a triple that is verified. The shares asked of
accepted calls are lower, since fewer encodings are accepted.

## Runs

| Driver                         | Result                                                                   |
| ------------------------------ | ------------------------------------------------------------------------ |
| `hash-property 300`            | 11 passed; 17 minimums met                                               |
| `gate-property`                | not run: #129                                                            |
| `spec-property 200`            | 37 passed; 71 minimums met, none deferred                                |
| `slow-property`                | 2 passed                                                                 |
| `evm-property 300`             | 25 passed; 81 minimums met, 1 deferred                                   |
| `MADHOUSE=1 evm-property 100`  | the scenario passed 100 sequences; its 4 minimums met                    |

A first `evm-property 300` failed two properties, both by a fault of the suite as it was changed for #128, not of
the verifier (`evm-property-300-suite-fault.log`): the encoding that gives an argument its own offset is
`abi.encodeCall`'s, and was held not to be; and 15% of accepted calls was asked where 11.7% are now drawn. The
random scenario was run with that first program; its code is the same.

`make test` (41 Forge tests), `scripts/check.py` and the 9 Python tests pass, and geas v0.3.3 assembles the
committed bytecode. Of `formal/` only `Scheme.Spec` was built.

No disagreement was found between the specification, `sphincs.py` and the verifier, in the execution specs or in
revm. Each of the 6,373 instructions of the runtime is run.

## Gas

A verification uses 80,502 to 81,147 gas over every digest and every code, 10 less than at `d06a1ad`; the bound
of the Foundry test, 81,200, has 53 to spare. The calls that returned true used 80,762 to 80,910 (283 calls) and
80,781 to 80,905 (616, the random scenario); README.md gives 80,817 to 80,895 as measured, the ten vectors.

## Seeded faults

Eight faults of `main.eas`, each failing on a first run: the six of `d06a1ad.md` that still apply, and two of the
size, call data cut in the padding taken and call data followed by more taken. Each of the two fails `a valid
call at every other size reverts` at once and `the verifier answers as the specification` within 20 tests.

## Not covered

The replaced codes gave the chains 1,594 of the 1,920 (layer, chain, digit).
