# leanSPHINCS

A stateless hash-based signature scheme for Ethereum, with a Lean 4 proof of its security.

> [!WARNING]
> **Under audit.** The scheme is currently undergoing an audit and may change for security reasons. Do not use in production.

## Parameters

| Property         | Value                                                                  |
| ---------------- | ---------------------------------------------------------------------- |
| Construction     | FORS `k=17, a=10` · hypertree `h=20+5+5` · WOTS+C `v=40, w=16, T=375`  |
| Security         | 159-bit SUF-CMA (single-user), classical random permutation model      |
| Signing limits   | 130,687 (standard) / 33,981,680 (automated) signing requests per key   |
| Signature        | 6,772 B                                                                |
| Keys             | 40 B public key, 32 B secret seed                                      |
| Message          | 40 B                                                                   |
| EVM execution    | ~80.8k gas on Prague (warm call, 80,783–80,861 measured; 900 Keccak-256 calls) |
| EVM calldata     | 469,912 gas floor (after Glamsterdam; absorbs execution)               |

A signing limit counts every signing request for the key of the forgery, including repeated requests and
requests that return no signature ([formal/SECURITYMODEL.md](formal/SECURITYMODEL.md)). The reference signer and
verifier do not enforce the limits. No theorem covers a key past its limit; see
[formal/SECURITYMODEL.md](formal/SECURITYMODEL.md#past-the-signing-limit) for how one term of the bound grows there.

The message is 40 bytes, and the scheme signs it as given. To sign a transaction or any other statement, sign a
40-byte collision-resistant hash of everything the signature authorises (for example the chain id, the account, the
nonce and the purpose): two statements with the same hash share every signature. A 40-byte hash gives up to 160 bits
of collision resistance. A 32-byte hash, such as Keccak-256, an EIP-712 digest or ERC-4337's `userOpHash`, padded
to 40 bytes still verifies, but gives at most 128 bits by the birthday bound. [EIP-8141](https://eips.ethereum.org/EIPS/eip-8141)
forms the message this way (`compute_sig_hash_40`, a 40-byte SHAKE256 output).

A cold call from another contract adds 2,500 gas on Prague. On Glamsterdam,
[EIP-8038](https://eips.ethereum.org/EIPS/eip-8038#parameters) raises that surcharge to 2,900 gas
(3,000 cold versus 100 warm).

The calldata figure is for a transaction whose data is only the canonical 7,108-byte `verify` call to a cold
contract. After Glamsterdam it is 15,000 + 64 × 7,108 = 469,912 gas: the call-data floor of 64 gas per byte of
[EIP-7976](https://eips.ethereum.org/EIPS/eip-7976), and the base cost of 12,000 plus the cold account access of
3,000 of [EIP-2780](https://eips.ethereum.org/EIPS/eip-2780). On Prague the floor of
[EIP-7623](https://eips.ethereum.org/EIPS/eip-7623) binds: for the test vector `pythonKey0_0` of
[evm/test/LeanSphincs.t.sol](evm/test/LeanSphincs.t.sol) the call has 276 zero and 6,832 non-zero bytes, which
is 27,604 tokens, and the floor 21,000 + 10 × 27,604 = 297,040 gas exceeds the standard cost of
21,000 + 4 × 27,604 = 131,416 gas plus execution. Other signatures move the Prague figure by a few hundred gas. A
transaction that wraps the call, or carries the signature in another way, costs something else.

## Start here

| Task                       | Read                                                           |
| -------------------------- | -------------------------------------------------------------- |
| Implement the scheme       | [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean) (normative) |
| Check the security claims  | [formal/README.md](formal/README.md)                           |
| Verify signatures on chain | [evm/README.md](evm/README.md) (reference verifier)            |
| Produce signatures         | [evm/sphincs.py](evm/sphincs.py) (Python reference signer)     |

The Lean specification is authoritative; the Python signer and EVM verifier are
reference implementations. The standalone Geas verifier ([evm/asm/main.eas](evm/asm/main.eas))
is assembled with pinned `geas v0.3.3` via [evm/Makefile](evm/Makefile) into [evm/bytecode/](evm/bytecode/),
with typed Solidity wrappers in [evm/src/](evm/src/) and Foundry tests in [evm/test/](evm/test/).
[scripts/check.py](scripts/check.py) checks that the bytecode, wrapper, and Lean statement checks stay consistent.

## Verify

```sh
(cd evm && make test)                                     # check Geas assembly/bytecode and run Foundry tests
(cd formal && lake exe cache get && lake build)           # Lean 4 proofs, axioms, and statement checks
(cd formal && lake comparator)                            # sandboxed statement, axiom, and kernel check (needs bwrap)
python3 scripts/check.py                                  # bytecode, wrapper, and Lean check consistency
```

## License

MIT or Apache-2.0.
