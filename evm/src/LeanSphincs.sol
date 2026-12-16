// SPDX-License-Identifier: MIT OR Apache-2.0
// leanSPHINCS: 159 bits (hash values of 20 bytes), layers 20 + 5 + 5 (top first),
// FORS 17x10; WOTS+C 40 chains of length 16, target sum 375.
pragma solidity ^0.8.20;

import {ILeanSphincs} from "./ILeanSphincs.sol";

/// @title LeanSphincs
/// @notice Constants and codehash validation helpers for the canonical leanSPHINCS verifier runtime.
/// @dev Validate a deployed verifier address once at deployment via `requireValidVerifier` so
///      `extcodehash` is pinned to `RUNTIME_CODEHASH`, then call `verifier.verify(pk, message, sig)`
///      directly on the returned `ILeanSphincs` handle. Deployed bytecode (`evm/bytecode/leansphincs.hex`,
///      assembled from `evm/asm/main.eas` with geas v0.3.3) uses PUSH0 (EIP-3855, Shanghai+).
library LeanSphincs {
    /// @notice Exact byte length of a leanSPHINCS public key: P (20) || root (20).
    uint256 internal constant PUBLIC_KEY_BYTES = 40;

    /// @notice Exact byte length of a leanSPHINCS message.
    uint256 internal constant MESSAGE_BYTES = 40;

    /// @notice Exact byte length of a leanSPHINCS signature: R (20) || FORS (3740) ||
    ///         three layers of (WOTS+C (804) || Merkle path).
    uint256 internal constant SIGNATURE_BYTES = 6772;

    /// @notice Keccak-256 codehash of `evm/bytecode/leansphincs.hex`.
    bytes32 internal constant RUNTIME_CODEHASH = 0x3fc46f3194d414f758716104954a0cd6bede0d79c5224043d7f4e19e36f058d6;

    /// @notice Thrown when a verifier address does not hold the exact expected runtime bytecode.
    error InvalidVerifierCodehash(address verifier, bytes32 actual, bytes32 expected);

    /// @notice Returns true iff `verifier` holds the exact pinned verifier runtime bytecode.
    function isValidVerifier(address verifier) internal view returns (bool) {
        return verifier.codehash == RUNTIME_CODEHASH;
    }

    /// @notice Validates that `verifier` holds the exact pinned runtime and returns it typed as `ILeanSphincs`.
    function requireValidVerifier(address verifier) internal view returns (ILeanSphincs) {
        bytes32 actual = verifier.codehash;
        if (actual != RUNTIME_CODEHASH) {
            revert InvalidVerifierCodehash(verifier, actual, RUNTIME_CODEHASH);
        }
        return ILeanSphincs(verifier);
    }
}
