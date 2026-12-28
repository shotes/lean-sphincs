The standalone EVM verifier of leanSPHINCS is written in [geas](https://github.com/fjl/geas)
(`#pragma target "shanghai"`, requiring only `PUSH0` / EIP-3855) and assembled with pinned `geas v0.3.3` (with stack checking and
`geas -f -check` enforced). Building and testing follow the same `Makefile` + `forge test`
workflow as [ethereum/sys-asm](https://github.com/ethereum/sys-asm):

```sh
make build                   # format-check and assemble asm/*.eas -> bytecode/*.hex (auto-installs geas v0.3.3 via Go)
make check                   # verify asm/*.eas formatting, zero stack-comment warnings, and bytecode match
make test                    # run make check + forge test
make fmt                     # format asm/*.eas with geas -f -w
forge test                   # run Foundry tests directly (ABI, constructor, library, and vectors)
```

Pass `GEAS=geas` if pinned `geas v0.3.3` is already on your `PATH`.

## Artifacts

| File | Purpose |
| --- | --- |
| [asm/main.eas](asm/main.eas) | Standalone verifier runtime (`.selector(...)` Solidity ABI) |
| [asm/ctor.eas](asm/ctor.eas) | Minimal 10-byte constructor (`#bytes code: .assemble("main.eas")`) |
| [bytecode/leansphincs.hex](bytecode/leansphincs.hex) | Deployed runtime bytecode (`10,362` bytes, plain hex) |
| [bytecode/leansphincs_initcode.hex](bytecode/leansphincs_initcode.hex) | Creation bytecode (`10,372` bytes = constructor + runtime, for `CREATE` / `CREATE2`) |
| [src/ILeanSphincs.sol](src/ILeanSphincs.sol) | Pure external Solidity interface (`STATICCALL`) matching `bytecode/leansphincs.hex` |
| [src/LeanSphincs.sol](src/LeanSphincs.sol) | Constants and codehash validation helpers pinning `RUNTIME_CODEHASH` (`isValidVerifier`, `requireValidVerifier`) |
| [test/LeanSphincs.t.sol](test/LeanSphincs.t.sol) | Foundry suite testing vectors, bit flips, ABI edge cases, constructor/`CREATE2`, and library helpers |

## ABI and `STATICCALL` usage

The standalone contract implements:

```solidity
verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external pure returns (bool)
```

Selector: `0xde8f50a1` (computed in `asm/main.eas` via `.selector("verify(bytes,bytes,bytes)")`).

- `pk` is the 40-byte public key `P || root` (20-byte public seed + 20-byte top Merkle root).
- `message` is the 40-byte message. To sign a transaction, sign a 40-byte collision-resistant hash of everything the signature authorises; a 32-byte hash padded to 40 bytes caps collision resistance at 128 bits (see the [README](../README.md)).
- `sig` is the 6,772-byte signature `R || FORS || 3 × (WOTS+C || Merkle path)`.
- Invalid signatures (off-sum codeword or root mismatch) return ABI `false` (32 zero bytes).
- **Canonical `abi.encodeCall` only**: calldata must be exactly `7,108` bytes (`0x1bc4`) with canonical offsets `(0x60, 0xc0, 0x120)`, lengths `40 / 40 / 6,772`, and all-zero ABI padding (`0xac..0xc4`, `0x10c..0x124`, `0x1bb8..0x1bc4`). Wrong argument lengths (including empty arguments), malformed calldata (non-zero `callvalue`, wrong selector, overflowing/truncated offsets or lengths), non-canonical offsets, dirty ABI padding, truncated tail padding (`7,096..7,107` B), and trailing bytes (`> 7,108` B) all revert. Standard Solidity callers (`ILeanSphincs.verify`, `abi.encodeCall`) always emit this exact 7,108-byte canonical encoding; raw forwarders must not pass deduplicated/reordered tails, dirty padding, truncated tails, or trailing bytes.
- Calldata for any verified `(pk, message, sig)` is therefore strictly unique and non-malleable. However, although the reference signer is deterministic, multiple distinct signatures can still verify for the same `(pk, message)`; callers needing replay protection must bind and consume a domain-separated nonce or action ID inside `message` rather than keying on `sig` or raw calldata.

### Calling from Solidity

Pin the verifier address once at deployment via `LeanSphincs.requireValidVerifier`, then call `verifier.verify(pk, message, sig)` directly (or inline `LeanSphincs.requireValidVerifier(addr).verify(...)` when the address is variable):

```solidity
// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.20;

import {ILeanSphincs} from "./ILeanSphincs.sol";
import {LeanSphincs} from "./LeanSphincs.sol";

contract Consumer {
    ILeanSphincs public immutable verifier;

    constructor(address verifierAddr) {
        verifier = LeanSphincs.requireValidVerifier(verifierAddr);
    }

    function check(
        bytes calldata pk, bytes calldata message, bytes calldata sig
    ) external view returns (bool) {
        return verifier.verify(pk, message, sig);
    }
}
```
