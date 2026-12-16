// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

/// @title ILeanSphincs
/// @notice Interface of the standalone leanSPHINCS verifier runtime (`evm/bytecode/leansphincs.hex`).
/// @dev `pk` is the 40-byte public key `P || root`; `message` is 40 bytes; `sig` is 6772 bytes.
///      Invalid inputs (wrong lengths under valid Solidity ABI decoding, off-sum codeword, or root
///      mismatch) return `false`. Malformed calldata (non-zero `callvalue`, wrong selector,
///      overflowing/truncated offsets or lengths) reverts, as do non-canonical ABI offsets
///      (`!= (0x60, 0xc0, 0x120)`) or non-zero ABI padding bytes (`0xac..0xc4`, `0x10c..0x124`,
///      `0x1bb8..0x1bc4`) for valid `40 / 40 / 6,772`-byte lengths. Calls made through Solidity
///      (`ILeanSphincs.verify` or `abi.encodeCall`) always emit canonical offsets and all-zero
///      padding. Any `calldatasize >= 7,096` with all-zero padding up to `7,108` is accepted.
///      Although the reference signer is deterministic, multiple distinct signatures can verify
///      for the same `(pk, message)`; callers needing replay protection must bind and consume a
///      domain-separated nonce or action ID inside `message`.
interface ILeanSphincs {
    function verify(
        bytes calldata pk,
        bytes calldata message,
        bytes calldata sig
    ) external pure returns (bool);
}
