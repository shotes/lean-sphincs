// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the 40-byte public key `P || root`; `message` is 40 bytes; `sig` is 6772 bytes.
///      Wrong lengths (under valid Solidity ABI), off-sum codewords, or root mismatches return
///      `false`; malformed calldata, non-zero `callvalue`, and non-canonical offsets or dirty ABI
///      padding for valid `40 / 40 / 6,772`-byte lengths revert (see `evm/README.md` for raw
///      calldata rules). Although the reference signer is deterministic, multiple distinct
///      signatures can verify for the same `(pk, message)`; callers needing replay protection
///      must bind and consume a domain-separated nonce or action ID inside `message`.
interface ILeanSphincs {
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}
