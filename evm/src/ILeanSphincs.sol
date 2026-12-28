// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the 40-byte public key `P || root`; `message` is 40 bytes; `sig` is 6772 bytes.
///      Off-sum codewords or root mismatches return `false`. Calls must use canonical
///      `abi.encodeCall` encoding (exact `7,108` bytes, offsets `0x60 / 0xc0 / 0x120`, lengths
///      `40 / 40 / 6,772`, zero ABI padding); wrong argument lengths, malformed calldata,
///      non-zero `callvalue`, non-canonical offsets, dirty ABI padding, truncated tail padding,
///      or trailing bytes revert (see `evm/README.md`). A revert, or a failure for too little gas,
///      returns no data and is not a verdict on the signature: compare the lengths with the
///      constants of `LeanSphincs` before the call to get `false` for another length. Meant for
///      `STATICCALL`: under `DELEGATECALL` a non-zero value of the calling frame makes it revert. Although
///      the reference signer is deterministic, multiple distinct signatures can verify for the
///      same `(pk, message)`; callers needing replay protection must bind and consume a
///      domain-separated nonce or action ID inside `message`.
interface ILeanSphincs {
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}
