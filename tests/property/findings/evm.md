# The EVM verifier: property tests

Driver `Property/Evm.lean`, with `Property/Evm/Call.lean` and `Property/Evm/Game.lean`; oracles `oracle/evm.py` and `oracle/signer.py`.

This file was written before pull request #90, at the sizes of then; the drivers and the seeded faults at `34833cf` are in [34833cf.md](34833cf.md).

    (cd evm && forge build)
    cd tests/property
    lake exe evm-property 300
    MADHOUSE=1 HEDGEHOG_ONLY=signed lake exe evm-property 100

The verifier is `evm/src/LeanSphincs.sol` at `28e21de`, compiled by `forge build` (forge 1.10.1, the compiler of `evm/foundry.toml`), 11,535 bytes of runtime code.
It runs in the Python execution specs (`ethereum-execution` 2.20.0, Cancun), which give the status, the output, the gas of the frame and, by a patch of the `KECCAK256` instruction, every hash input.
The gas that Foundry measures is that of the frame plus 136, the call from its test contract: with that added, the execution specs give the nine figures of `execution_gas_of_each_vector` in `evm/gas.json` to the unit.

## What was tested

| Property | Against | Cases | Result |
| --- | --- | --- | --- |
| the vectors of the Foundry test, and their gas | the 10 accepted and 26 refused vectors of `evm/test/LeanSphincs.t.sol`, `Spec.verify`, `evm/gas.json` | 36 | pass |
| the worst case of the gas model is the recorded bound | `execution_gas_model` of `evm/gas.json`, maximised again over the digits | 1 | pass |
| the other figures of `evm/gas.json` are those of the scheme and of the vectors | `evm/sphincs.py`, `scripts/scheme.py`, the call data of the 10 accepted vectors | 1 | pass |
| the digit sum in lanes | the sum digit by digit | 3,000 | pass |
| the digit sum of the verifier, on a code in the place of a hash | the sum digit by digit; `execution_gas_of_invalid_digit_sums` of `evm/gas.json` | 300 | pass |
| a selector one bit away, and a call with value, revert | a revert | 300 | pass |
| the verifier answers as the specification, hash by hash | `Spec.verify` over Keccak-f[1600], `sphincs.verify`, the ABI decoder of Solidity, the gas model and the bound | 300 | pass |
| bytes that must be zero, set in more than one place, are refused | `Spec.verify` on the signature as signed, the bound | 75 | pass |
| a signature at a counter of `2^16` or more is accepted | `Spec.verify`, `sphincs.verify`, the gas model | 75 | pass |
| a signature at an offset of 256 or more is accepted | `Spec.verify`, the bound | 75 | pass |
| a root one bit from the key's is refused | `Spec.verify`, `sphincs.verify` | 300 | pass |
| a refused call uses no more gas than the recorded bound | `execution_gas` of `evm/gas.json` | 300 | pass; failed at `1758c48`: finding 1 |
| a refused call runs no more hashes than a verification | 812 | 300 | pass; failed at `1758c48`: finding 1 |
| what the keys have signed is what the three verifiers take | a model of the signatures made (`Property/Evm/Game.lean`) | 1 script, 100 random sequences | pass |

"The fourth property" below is `the verifier answers as the specification, hash by hash`.

`a root one bit from the key's is refused` signs for the key whose root differs in one bit, so that the signature reaches the root of the key and only the comparison of the roots refuses it.

The two on a refused call flip one bit of the counter of the top layer of a signature. On the verifier of `1758c48` each failed on its first or second case, and they were kept in a group of findings that must fail. Upstream fixed the finding; they pass, and are in the group with the rest.

The fourth property draws a key, a message, a change and an encoding:

- keys that keep `2^b` top leaves from any offset, so the top leaf takes any of its 18 bits;
- a signature as signed, signed again at another counter, signed at a digit sum of 339 or 341, with a counter replaced, made for a root one bit away, with a bit flipped in any field, with two parts exchanged, for another message or key, shorter or longer;
- the encoding of `abi.encodeCall`, and ten others: a dirty byte after `P`, the root or `m`; bytes between the head and the signature; bytes after it; less padding; a padding byte set; another length word; another offset word; call data cut short; an offset into the head; another selector.

Half the cases pair a signature that would be accepted with one of the ten: an encoding shows on such a signature, and a change on call data that the decoder reads as written.

Six properties make the calls that it does not:

- It sets one byte that must be zero, in one field. `bytes that must be zero, set in more than one place` sets up to four after `P`, after the root or after `m`, one after each, or the same bytes after `P` and after `m`: the verifier shifts those two words to their first such byte and takes the `or`, and the same bytes would cancel in an exclusive or.
- It signs a layer again at the second or third counter, which is a few hundred. `a signature at a counter of 2^16 or more` signs it at the first counter from a start up to `2^32 - 2^13`: no signer returns such a counter, and the verifier must take it, at the gas of the model.
- It puts at most 80 bytes between the head and the signature. `a signature at an offset of 256 or more` puts 96 to 2,079 there, so the offset word has a second byte, with the padding after the signature or without.
- It draws whole selectors and calls statically. `a selector one bit away, and a call with value` flips each bit of the selector of a valid call, and sends 1 wei or more with it.
- No signature has a digit sum far from the target, and `the digit sum in lanes` runs the Python twin of the Yul that `evm/gen.py` writes. For `the digit sum of the verifier` the oracle answers the encoding hash of the bottom layer with a code of its choice: one whose digits sum to the target goes on to the chains, and any other is refused there, after 179 hashes, at the 23,759 gas that `evm/gas.json` records. The codes sum to 84 and 212, which are the target less 256 and less 128, to 339 and 341, to 0 and to 540.
- `the other figures of evm/gas.json` reads what no other property does: the parameters and the sizes against `evm/sphincs.py` and `scripts/scheme.py`, the zero bytes of each vector counted again, the sample of 1,000 signatures within what the model gives, and the three refused calls in order under the bound.

The scenario (`Property/Evm/Game.lean`) keeps a state: the signatures that keys have made, and for each one-time key the signatures it made.
A one-time key can sign the same value at more than one counter, and each of those fits any signature that passes through its place.

- Its commands sign a message, sign a layer of a signature again at another counter, put a signature together from parts of two, and flip a bit.
- After each, the specification, `sphincs.py` and the verifier must all answer as the model does.
- `scenarioFrom` of lean-hedgehog runs them: the script once, or random sequences of 1 to 12 commands with `MADHOUSE=1`.
- A verifier keeps no state, so the scenario reaches no rule that the fourth property cannot. It reaches signatures that no signer returned and that are valid, which the fourth property does not make.

On 300 cases the verifier answered as the specification on every call, and reverted exactly when the decoder of Solidity does.
On every call with no byte set that must be zero, the inputs of its KECCAK256 instructions were the inputs of the specification's Keccak-256, in the same order, and no other: 179, 386 or 593 on a signature refused at a digit sum, 812 on one that reaches the root.
With such bytes set in more than one place the generated verifier refused, and its hash inputs were still those of the specification on the signature as signed: `evm/gen.py` says that none of those bytes enters a hash.
No call, in any encoding, used more gas than the bound of `evm/gas.json`. On every call whose three digit sums are the target, accepted or refused at the root, the gas was `base + Σ digit_costs` to the unit.

## Findings

### 1. A refused call could cost more than the worst case that the repository stated

Fixed upstream. Pull request #67, opened on 2026-12-10 while this suite was being written, states the same. It was merged that day as `28e21de`: `wots` now returns false before any chain when the digit sum is not the target. This section describes `main` at `1758c48`, the commit before; what the suite says of the fix is at its end.

- Where: `evm/gen.py`, the assembly function `wots`, and the three places that stated the bound:
  - `README.md`: "EVM execution | ≤ 82,988 gas (warm call; +2,500 cold; 812 Keccak-256 calls)";
  - `scripts/scheme.py`, `execution_gas`: "The exact worst-case gas of one verification", printed as "execution at most 82,988 gas";
  - `evm/gas.json`: `"execution_gas": 82988`, `"hash_calls": 812`.
- `wots` computed the digits and their sum, ran the 36 chains, and returned the leaf with a flag; the main body looked at the flag after the call. The docstring of `evm/gen.py` said so: "it runs the chains either way".
- A layer whose digits sum to `s` ran `540 - s` chain steps. At the target that is 200. Below the target it is more, up to 540.
- So a call refused at the top layer, whose digits summed to less than about 289, cost more than any accepted call. The digits of a wrong counter are 36 uniform digits: their sum is 270 on average.
- The specification refuses such a signature before the chains: `wotsPkFromSig` returns `none` when the sum is not the target.

Counterexample, shrunk: the key of the seed `00 … 00` at `b = 4`, the message `00 07 0e … f5`, the signature of `sphincs.py` with the top bit of the counter of its top layer flipped (`000003f2` becomes `010003f2`): 883 hashes and 85,312 gas.

A run prints the counterexample that it shrinks to, and that is not the same one on every run. With the verifier of `1758c48` and its `evm/gas.json` put back, these two are printed again:

    git checkout 1758c48 -- evm/src/LeanSphincs.sol evm/gas.json
    (cd evm && forge build)
    cd tests/property
    HEDGEHOG_ONLY="more hashes" HEDGEHOG_RECHECK="0 2586252996663151575 7092336639871011191" lake exe evm-property
    HEDGEHOG_ONLY="more gas" HEDGEHOG_RECHECK="1 15587781341457288963 18157519092087365639" lake exe evm-property
    cd ../..
    git checkout HEAD -- evm/src/LeanSphincs.sol evm/gas.json
    (cd evm && forge build)

    ✗ a refused call runs no more hashes than a verification failed after 1 test and 6 shrinks.
        m 00070e15 … eef5, the counter of layer 2 is 010003f2
        the specification refuses it after 605 calls of the permutation
        the call runs 883 hashes, and a verification is 812
    ✗ a refused call uses no more gas than the recorded bound failed after 1 test and 5 shrinks.
        m 02091017 … f0f7, the counter of layer 2 is 01001315
        the specification refuses it after 605 calls of the permutation
        the call uses 83882 gas, and the bound is 82988

Measured at `1758c48` on twelve signatures of three keys, each with one bit flipped (1,872 calls; the honest ones used 81,844 to 82,039 gas):

| Bit flipped in | Calls | Over 82,988 gas | Most gas |
| --- | --- | --- | --- |
| the counter of the top layer | 386 | 272 (70%) | 89,540 |
| a chain value of the middle layer | 108 | 77 (71%) | 87,495 |
| a sibling of the middle layer | 11 | 10 | 87,576 |
| the counter of the bottom or the middle layer | 770 | 0 | 70,523 |
| a chain value or a sibling of the top layer | 128 | 0 | 82,039 |
| the randomizer, FORS, the bottom layer | 469 | 0 | 68,944 |

A change below the top layer changes what the top layer signs, and so its digits.

Larger figures, by hand, at `1758c48` (`oracle/evm.py`, `call`):

| Call | Gas | Hashes |
| --- | --- | --- |
| an honest signature | 81,961 | 812 |
| the same, the counter of the top layer replaced by one of `2^21` tried, digit sum 134 | 93,012 | 1,000 |
| no key: random bytes, the counters of the two lower layers ground to the target, the top one to a digit sum of 142 | 92,507 | 992 |
| the bound of the README | 82,988 | 812 |

The second row needs a signature and `2^21` hashes; the third needs nothing but `2^21` hashes three times.
All digits zero would have been 1,134 hashes and about 104,000 gas; no counter of 32 bits is likely to give it.

What it touched: a caller that gave the verifier a gas limit taken from the bound, or a tool that priced a call by it, was right for every accepted signature, and wrong for seven in ten of those refused at the counter of the top layer.
The answer of the verifier was the specification's in every case here.

History, read on 2026-12-10 and 2026-12-11:

- Pull request #24 moved the check after the chains, so that only the main body halts, and said: "A signature refused for its digit sum now costs the chains of its layer". The bound then was "≤ 82,109", the largest of 1,000 signatures.
- Issue #59 showed that figure was no bound and gave a formula over the digits. It set aside "the early `return false`s, which only make a call cheaper". Its two measured calls have all three sums at the target.
- Pull request #62 put the formula in `evm/gen.py`, which said "every non-early-exit call has constant cost plus a per-digit branch cost" and maximised "over all valid WOTS+C digit vectors summing to T". `README.md` and `scripts/scheme.py` then dropped the condition.
- Pull request #67 returns false inside `wots`, before the chains, and reorders it so that an accepted call costs 36 gas less. `evm/gas.json` records 82,952, and `README.md` says "any input". `evm/gen.py --measure` now measures, on each layer, a signature that carries the least-sum counter of `2^16`, and requires the refused call under the bound.

Two ways out were open:

- Say it: the bound is for a call whose digit sums are the target, and a refused call is bounded by 1,134 hashes.
- Or leave the layer when the sum is wrong. One line in `wots`, after the sum is computed, did it:

      if iszero(ok) { leave }

  With that line at `1758c48` (11,597 bytes of runtime code) the 35 Foundry tests passed, this suite passed, the counterexample above used 61,776 gas and 593 hashes, and each of the nine accepted vectors used 87 gas more: the bound would have been 83,075.

Upstream took the second, with a `return` in the place of `leave`.

The Geas verifier of pull request #26 (`evm/geas/LeanSphincs.bin` at `2dc93d8`) stops before the chains: a call refused at the top layer uses 52,466 gas and 593 hashes there.

On `28e21de` the suite says:

- `evm-property 300` passes. No call of its 300 cases, in any encoding, uses more than 82,952 gas, and on every call with no byte set that must be zero the hash inputs are those of the specification and no other.
- Both properties of this finding pass at 300 cases.
- The counterexample above uses 61,522 gas and 593 hashes; the honest signature it was made from uses 81,786, which is 36 less than before.
- Of 400 more calls, measured on 2026-12-11, the most used 82,044 gas. One refused at a digit sum used 23,759 at the bottom layer, which is the figure of `execution_gas_of_invalid_digit_sums` in `evm/gas.json`, up to 42,761 at the middle layer and up to 61,659 at the top one.
- With the chains of a refused layer put back, the driver fails: V9 of the seeded faults.

### 2. The Foundry test does not vary the encoding of a call

Fixed upstream. Pull request #72 was merged on 2026-12-11 as `f3b25a4`: each valid vector of the Foundry test is now also sent with the signature 32 bytes further on, with a padding byte set, and with a byte after the padding. This section describes the test before it, at `2996a48`; this branch is past it.

`evm/test/LeanSphincs.t.sol` calls the verifier with `abi.encodeCall`, and then flips every bit of the four words of the key and the message, a bit of every byte of the signature, and every bit of each counter; it sets the bytes that must be zero, and declares or encodes a signature one byte shorter or longer.
The offset word is always `0xa0`, the padding always 18 zero bytes, and nothing follows it.

Three verifiers that read the call data wrongly pass all 36 tests (`forge test`), and each fails here within 100 cases:

| Fault put in `evm/src/LeanSphincs.sol` | `forge test` | `evm-property` |
| --- | --- | --- |
| the offset word is ignored: the signature is read at byte 196 | 36 pass | fails: bytes between the head and the signature |
| a padding byte that is not zero is refused | 36 pass | fails: a padding byte set |
| call data longer than 5,860 bytes reverts | 36 pass | fails: bytes after the signature |

The verifier of the repository does none of this: it reads the signature where the offset word says, and ignores what it does not read, as the ABI decoder of Solidity does.
`evm/gen.py` says that "a key and a message have one encoding" and that "bad calldata reverts"; it does not say which of these three calls is bad call data, and the tests take either answer.
A test for each: a valid call with 32 bytes between the head and the signature and the offset `0xc0`; one with a padding byte set; one with a byte after the padding.
The open pull request #26 has the first of the three for its Geas verifier, compared with this one (`test_geas_noncanonical_offset`); `main` has none.
Pull request #72 added the three to `check()` of `evm/gen.py`. On `f3b25a4` each of the three verifiers fails ten of the 36 tests, the ten of valid signatures.

## Seeded faults

Each fault was put in `evm/src/LeanSphincs.sol` at `28e21de` alone, built with `forge`, and run in the verifier's place (`LEANSPHINCS_VERIFIER_RUNTIME`).
The verifier is the same at `2996a48`, where the Foundry test has one vector more (pull request #73): the column of `forge test` is of that tree, and the two columns after it are of `28e21de`, but for V12.
This branch is on `e9adf0e`, where the verifier is the same and the Foundry test makes each valid call in three more encodings (pull request #72): since then V1, V10 and V11 fail ten of the 36 tests each. The other rows were not run again there.

| | Fault | `forge test` | `evm-property`, 100 cases | The scenario, 15 random sequences |
| --- | --- | --- | --- | --- |
| V1 | the offset word is ignored: the signature is read at byte 196 | 36 pass | fails: the verifier answers as the specification | passes |
| V2 | the low bytes of `m1` are not checked | 10 fail | fails: the verifier answers as the specification | passes |
| V3 | a digit sum above the target is taken | 3 fail | fails: the vectors; the verifier answers as the specification | passes |
| V4 | the top level of the top tree takes the value on the left always | 3 fail | fails: the vectors; the verifier answers as the specification | fails |
| V5 | a longer signature is taken | 10 fail | fails: the verifier answers as the specification | passes |
| V6 | the digit sum of layer 1 is not checked | 2 fail | fails: the vectors; the verifier answers as the specification | passes |
| V7 | the last byte of the root is not compared | 1 fails | fails: the vectors; a root one bit from the key's is refused | passes |
| V8 | the two high bytes of a counter are read as zero | 10 fail | fails: a refused call runs no more hashes than a verification | fails |
| V9 | the chains of a refused layer run before it stops: the verifier of `1758c48` | 36 pass | fails: the verifier answers as the specification | passes |
| V10 | a padding byte that is not zero is refused | 36 pass | fails: the verifier answers as the specification | passes |
| V11 | call data longer than 5,860 bytes reverts | 36 pass | fails: the verifier answers as the specification | passes |
| V12 | the two high bytes of a counter are read in each other's place | 1 fails; 35 passed at `28e21de` | fails: the vectors; the fourth property passed a run of 100 cases and failed one of 300 | not run |

- "The vectors" is the property that runs the vectors of the Foundry test again, so it fails where an accepted or a refused vector of `forge test` does. The generated properties caught each fault on their own.
- V1, V10 and V11 are finding 2.
- V9 is finding 1 put back: on a signature refused at the bottom layer the verifier hashes 381 inputs, and the specification 179. `forge test` passes it; pull request #67 says that `evm/gen.py --measure` now refuses it.
- V8 passed one run of four at 100 cases. A signer's counter has no high byte set, so the fault shows only on a counter changed there, which the fourth property draws in about one case of a hundred: it failed in the three other runs, after 85, 7 and 86 cases. The property that flips a bit of the top counter fails on its first case in each of those three, and now runs on another bytecode as well as on the verifier.
- V12 is the fault of pull request #73, which added the vector that fails on it (`python_counter_fedcc3cc`); before it the 35 tests passed, the flipped bits of the counters included, since such a verifier still refuses.
  Here the fourth property compares the inputs of the hashes, so one flipped bit of a high byte of a counter shows it: a run of 300 cases failed at its 48th, shrunk to bit 0 of byte 3186 of the signature, "the verifier hashes other inputs than the specification: its 179 against 179".
  It draws such a bit in one case of 52, so a run of 100 cases holds one in about six runs of seven; one run of 100 passed.
- At `1758c48`, a first run at 100 cases, before the generator paired a signature with an odd encoding, missed V2: a byte that must be zero shows only on a signature that would be accepted, and the two were drawn apart, together in one case of a hundred.
- In that run V7 was caught by the upstream vector alone. The property on the root was added for it.
- The scenario caught V4 and V8 here, and V8 alone in the run at `1758c48`: its sequences are random. It calls in the canonical encoding and makes no signature off its digit sum.
- `a signature at a counter of 2^16 or more is accepted`, added since, fails on its first case on V8 and on V12: neither is left to the draw of a bit.

Seven more, each on a call that the properties above did not make. They were put in the verifier at `2996a48`; the last column is the property that fails, which it did within five cases.

| | Fault | `forge test` | `evm-property`, 100 cases |
| --- | --- | --- | --- |
| V13 | the bytes that must be zero are checked by the exclusive or of the two words, not their `or` | 36 pass | bytes that must be zero, set in more than one place, are refused |
| V14 | a counter of the top layer with one of its two high bytes set is refused | 36 pass | a signature at a counter of `2^16` or more is accepted |
| V15 | an offset word above 255 reverts | 36 pass | a signature at an offset of 256 or more is accepted |
| V16 | the addresses keep the bytes after `P`: `tail` is `shl(64, P)` | 36 pass | bytes that must be zero, set in more than one place, are refused |
| V17 | a call with value is taken: `verify` is `payable` | 36 pass | a selector one bit away, and a call with value, revert |
| V18 | the digit sum is kept in one byte and compared with 84 | 36 pass | the digit sum of the verifier, on a code in the place of a hash |
| V19 | the lowest bit of the selector is not compared: five bytes of the bytecode | not run | a selector one bit away, and a call with value, revert |

- V13 takes a key and a message whose bytes that must be zero are the same after `P` and after `m`. The Foundry test sets those bytes in every subset of the three fields, never the same in two. Made in `evm/gen.py` and generated again, it passes `scripts/check.py` and the 36 tests, at a bound of 82,949.
- V16 changes no answer: the bytes are refused at the end. It shows in the hash inputs alone: with a byte set after `P` it stops at a digit sum of its own, after 179 hashes, where the generated verifier runs the 812 of the specification and then refuses. It is held to that only as the generated verifier; in another bytecode it passes, as the Geas verifier does.
- V18 takes a code whose digits sum to 84, which is 340 less 256. The sum of 36 digits is 270 on average, and 84 is nearly seven standard deviations below: no search of `2^32` counters is likely to find one, so no signature shows it.
- V14 and V15 are clauses written to refuse, and V17 and V19 change the dispatcher that the compiler writes: none is a slip of `evm/gen.py`. They are the calls that nothing tested.

## The Geas verifier of pull request #26

`LEANSPHINCS_VERIFIER_RUNTIME=<runtime of evm/geas/LeanSphincs.bin> lake exe evm-property 300` ran the hand-written verifier of the open pull request #26 (head `2dc93d8`, 14,037 bytes of runtime code) in the place of the generated one.

- It answers as the specification on 300 cases, in every encoding, and on the 35 vectors.
- Its hash inputs are those of the specification, and no other, on every call where no byte that must be zero is set.
- A call refused at the counter of its top layer runs no more than 812 hashes there, on 300 cases.
- It has two paths: the offset `0xa0` is read in place, and any other offset is decoded by a `staticcall` to itself. Both gave the same answers.
- It is not held to `evm/gas.json`, which measures the generated verifier.
- Its own test, `evm/test/LeanSphincsGeas.t.sol`, calls it at the offset `0xc0` and compares it with the generated verifier.
- It takes a counter of `2^16` or more and an offset of 256 or more, reverts at a selector one bit away and at a call with value, and stops at a digit sum that is not the target, a sum of 84 included.
- It refuses bytes that must be zero wherever they are set, and it hashes them: its `tail` is `shl(64, P)`, and the check comes at the end. Only the refusal is asked of another bytecode.

No finding. It was run again on 2026-12-11 with the driver as it is now, the six properties above included.

## Checked once, by hand

The 390,040 gas of the calldata floor in the repository's `README.md` is `12,000 + 3,000 + 64 * 5,860`, with the figures of EIP-2780 and EIP-7976.

## What was not found upstream

The issues and pull requests of `ethereum/lean-sphincs` up to #71 were read on 2026-12-11.

- #67 is finding 1, found there by other means on the same day, and merged.
- #55 and #56 are holes in the test vectors of the same kind as finding 2: the top leaf, and the digit sum. Both are closed.
- #58 adds a vector at a counter that is not the least. The property here signs layers again at other counters.
- #59 and #62 are the history of finding 1.
- #57 pins the compiler; #63 is about the length of a message.
- #69 and #70, closed and not merged, prove that the Yul of the verifier answers as `Spec.verify`.
- #26, open, tests its Geas verifier at another offset word. Nothing is about the offset word in the tests of `main`, and nothing anywhere is about the padding or bytes after it.
