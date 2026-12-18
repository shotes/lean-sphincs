# Main `d06a1ad`

Pull request #120 was merged as `99e1585`, four commits after the head `d3be70e` that
[pr120-d3be70e.md](pr120-d3be70e.md) records. Those commits wrote the verifier again: one ladder of 15 steps shared
by the 40 chains, and the levels of FORS on the macro of the other paths. The runtime is 10,490 bytes (it was
15,187), code hash `67fd38eb…be32f170`, and README.md gives 80,827 to 80,905 gas as measured, with 81,200 as the
bound of the Foundry test. `formal/Scheme/` and `evm/sphincs.py` are those of `27c690a` but for a comment.

Outside `tests/` the tree is main `d06a1ad`. The suite is that of `pr120-d3be70e.md` with its later properties;
the oracle reads the new wording of `evm/README.md`, and nothing else changed.

## Runs

| Driver                         | Result                                                                   |
| ------------------------------ | ------------------------------------------------------------------------ |
| `hash-property 300`            | 11 passed; 17 minimums met (at 100, two were deferred)                   |
| `gate-property`                | 1 passed, 4 failed as they must (findings 4 and 5)                       |
| `spec-property 200`            | 37 passed; 71 minimums met, none deferred                                |
| `slow-property`                | 2 passed                                                                 |
| `evm-property 300`             | 21 passed; 72 minimums met, the 3 of the one scripted scenario deferred  |
| `MADHOUSE=1 evm-property 100`  | the scenario passed 100 sequences; its 4 minimums met                    |

`make test` (41 Forge tests), `scripts/check.py` and the Python tests pass, and geas v0.3.3 assembles the committed
bytecode. Of `formal/` only `Scheme.Spec` was built: the proofs of #113 were not.

No disagreement was found between the specification, `sphincs.py` and the verifier.

## Gas

Foundry measures 145 more than the frame uses, as before. Over every digest and every code a verification uses
80,512 to 81,157 gas: the same 645 between the two as at `d3be70e`. The bound of the Foundry test, 81,200, holds
for any input with 43 to spare; it had 2 at `d3be70e`.

The calls that returned true used 80,787 to 80,939 (346 calls) and 80,769 to 80,920 (591, the random scenario):
on both sides of the 80,827 to 80,905 that README.md gives as measured, which are the least and the most of the
ten vectors.

## Seeded faults

Seven faults of `main.eas`, each assembled and run in the verifier's place, each failing on a first run.

| Fault                                                   | Fails                                                              |
| ------------------------------------------------------- | ------------------------------------------------------------------ |
| the last byte of the padding of the signature not read  | `each bit of padding, set alone`; the sweep of the bits            |
| the offset word of the signature not compared           | the sweep of the bits                                              |
| a wrong length reverts                                  | `an argument of another length`; the sweep of the bits             |
| other offsets or dirty padding return false             | `a signature whose tails are moved`; the sweep of the bits         |
| the bound of a length one byte wide                     | `an argument of another length`, test 3                            |
| the quick path asks for 7,097 bytes                     | `a valid call cut at each length`                                  |
| a chain of digit 0 starts at its second step            | the vectors; `with hashes replaced by chosen words`, test 2        |

## Not covered

The replaced codes gave the chains 1,501 of the 1,920 (layer, chain, digit). The chains now share one ladder, so
a digit is run by the same code at every chain.

## More properties, on the same commit

Five properties were added to `evm-property`, and a kind of case to another. `evm-property 300` with them: 24
passed, 82 minimums met, none deferred (`evm-property-3-300.log`); the fifth below was added after that run and
passed alone (`evm-property-4-deploy.log`). The other drivers were not run again.

| Property                                                         | What it holds                                                |
| ---------------------------------------------------------------- | ------------------------------------------------------------ |
| `revm answers as the execution specs, to the unit of gas`        | the verifier behind a caller that measures its STATICCALL (`oracle/asm/wrapper.eas`), in the execution specs and in the anvil of Foundry 1.9.0: the same success, return data and gas on 300 calls |
| `every instruction of the runtime is run`                        | 83 calls run each of its 6,374 instructions; a verification reaches 1,792 bytes of memory and a stack of 12, whatever its input |
| `a key and a message inside the signature`                       | offsets that point into the bytes of the signature: reverts when the lengths are right, false when not |
| `a valid call cut at each length`                                | now also with 50,000 bytes after it: the same answer at the same gas |
| `a creation transaction in revm makes the runtime`               | a real creation leaves the runtime (2,310,175 gas), and fails with value |
| `with hashes replaced by chosen words`                           | now also on bytes that no key signed: one value 6,772 times, or any bytes, every hash run on them |

No instruction of the runtime is left that no call runs, and none of these properties found a disagreement.

`LEANSPHINCS_ANVIL` names the anvil; the two properties of revm need it, and start it on a free port of this
machine.

The replaced codes gave the chains 1,566 of the 1,920 (layer, chain, digit) in this run.
