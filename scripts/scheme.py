#!/usr/bin/env python3
"""The cost model of leanSPHINCS: the size of a signature and what key generation, signing and verification cost,
for the parameters of formal/Scheme/Spec.lean.

    python3 scripts/scheme.py            prints them

The unit of every cost is the Keccak-f permutation: a call of l bytes to Keccak-256 or SHAKE256 costs
floor(l / 136) + 1 of them, and SHAKE256 one more per further 136 bytes of output.

A key keeps a subtree of 2^b leaves of the top layer (the nodes above it are pseudorandom surrogates) and grinds
the randomizer of a signature until its index lands in it, 2^(TOP - b) attempts on average, one permutation each; the
two lower trees of a signature are rebuilt when it is made. As in Scheme/Spec.lean, the signer keeps every node of
its kept subtree and the surrogates above it (`state_bytes`); the lifetimes are the limits formal/ proves (LIMITS).
"""

import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- the parameters, which formal/Scheme/Spec.lean defines
# (formal/StatementsCheck.lean, which scripts/check.py writes, states them to Lean)

N = 20            # bytes of a hash value
BITS = 8 * N - 1  # the security level: formal/Statements/Security.lean bounds a forgery by q / 2^159
LAYERS = (20, 5, 5)  # the heights of the layers, top first
TOP, LOWER = LAYERS[0], LAYERS[1:]
HEIGHT = sum(LAYERS)  # h: 2^h FORS instances
FORS_TREES, FORS_HEIGHT = 17, 10
MESSAGE = 40  # bytes of a message
CHAINS, CHAIN_LENGTH, TARGET_SUM = 40, 16, 375
STANDARD, AUTOMATED = 10, 20  # the two pruning profiles: the signer keeps the first 2^b leaves of the top tree
# the fewest chains that encode a hash value: 40 chains of 16 positions (4-bit digits) are 160 bits, the first 160
# of the 256 bits of the encoding hash
assert CHAIN_LENGTH ** (CHAINS - 1) < 2 ** (8 * N) <= CHAIN_LENGTH**CHAINS

ADRS = 22   # bytes of FIPS 205's compressed address (ADRSc)
RATE = 136  # bytes Keccak-256 (and SHAKE256) absorbs per Keccak-f permutation

# The two pruning profiles: the height b of the subtree of the top layer a key keeps.
PROFILES = [
    dict(name="standard users", kept=STANDARD),
    dict(name="automated users", kept=AUTOMATED),
]
# The signing request limits proved in Lean at 159 bits, by profile (formal/Statements/Security.lean: the theorems
# unforgeabilityStandardUsers and unforgeabilityAutomatedUsers); formal/StatementsCheck.lean, which scripts/check.py writes, states them to Lean.
LIMITS = {STANDARD: 130_687, AUTOMATED: 33_981_680}


def reach(b):
    """The height reachable by a key that keeps 2^b leaves of the top layer: it signs with 2^reach(b) of the
    2^HEIGHT FORS instances (every lower tree is rebuilt in full)."""
    return b + sum(LOWER)


# ---------------------------------------------------------------- hash calls


def cost(length):
    """Keccak-f permutations of a hash of `length` bytes."""
    return length // RATE + 1


def call(payload):
    """Keccak-f permutations of a tweakable hash call: P (n bytes) || ADRS || payload."""
    return cost(N + ADRS + payload)


def n_sum(v, q, s):
    """Number of v-tuples in [0, q - 1] with sum s."""
    poly = [1]
    for _ in range(v):
        new = [0] * (len(poly) + q - 1)
        for i, c in enumerate(poly):
            for d in range(q):
                new[i + d] += c
        poly = new
    return poly[s] if 0 <= s < len(poly) else 0


ALPHA = n_sum(CHAINS, CHAIN_LENGTH, TARGET_SUM) / CHAIN_LENGTH**CHAINS  # a counter gives the target sum
TRIES = 1 / ALPHA  # expected counters per WOTS+C signature

STEP, NODE = call(N), call(2 * N)  # a chain step or FORS leaf; a node
# One derivation: SHAKE256(P || ADRS || SK.seed), which absorbs 74 bytes in one permutation and gives its output in
# blocks of 136 bytes, one more permutation for each block after the first.
SEED = 32   # bytes of SK.seed
DERIVE = cost(N + ADRS + SEED)
assert DERIVE == 1


def derive(count):
    """Permutations of one SHAKE256 call that gives `count` secrets of n bytes."""
    return DERIVE + -(-count * N // RATE) - 1


WOTS_DERIVE = derive(CHAINS)                         # the chain starts of a one-time key: one call
FORS_TREE_DERIVE = derive(2**FORS_HEIGHT)            # the leaf secrets of one FORS tree: one call
WOTS_PK = call(CHAINS * N)                           # the one-time public key, from its chain ends
FRAME = 2 + 18  # 0x00, the length of the context, the context (18 bytes): FIPS 205's framing of the message
RND_LENGTH = 32 + N + FRAME + MESSAGE     # PRF_msg over SK.prf || P || M' (112 bytes): the randomizer
DIGEST_LENGTH = 3 * N + FRAME + MESSAGE   # the digest, R || P || root || M' (120 bytes)
RND, DIGEST = cost(RND_LENGTH), cost(DIGEST_LENGTH)
KEYS = DERIVE            # P and SK.prf from SK.seed: one SHAKE256(tag || 0^8 || b || ADRS(type 9) || S), 52 bytes read; the kept subtree is the first 2^b top leaves
ENCODING = call(N + 4)   # the WOTS+C encoding of what a one-time key signs, per counter
ROOTS = call(FORS_TREES * N)  # T_k: the k FORS roots into the FORS key

LEAF = WOTS_DERIVE + CHAINS * (CHAIN_LENGTH - 1) * STEP + WOTS_PK  # one leaf of a tree: a WOTS+C key
FORS_SIGN = FORS_TREES * (FORS_TREE_DERIVE + 2**FORS_HEIGHT * STEP + (2**FORS_HEIGHT - 1) * NODE) + ROOTS
FORS_VERIFY = FORS_TREES * (STEP + FORS_HEIGHT * NODE) + ROOTS
WOTS_SIGN = ENCODING * TRIES + WOTS_DERIVE + TARGET_SUM * STEP   # one layer's one-time signature
WOTS_VERIFY_STEPS = (CHAIN_LENGTH - 1) * CHAINS - TARGET_SUM  # chain steps left to the verifier, per layer
# A lower tree, rebuilt at every signature: its leaves and every node up to its root, which the layer above signs.
LOWER_TREES = sum(2**hl * LEAF + (2**hl - 1) * NODE for hl in LOWER)

SIZE = N + FORS_TREES * (FORS_HEIGHT + 1) * N + sum(4 + CHAINS * N + h * N for h in LAYERS)  # bytes of a signature: R, FORS, a WOTS+C signature and a path per layer

VERIFY = (DIGEST + FORS_VERIFY + len(LAYERS) * (ENCODING + WOTS_VERIFY_STEPS * STEP + WOTS_PK)
          + HEIGHT * NODE)
VERIFY_CALLS = 1 + FORS_TREES * (FORS_HEIGHT + 1) + 1 + len(LAYERS) * (2 + WOTS_VERIFY_STEPS) + HEIGHT


def keygen(b):
    """Permutations of the key generation of a key that keeps 2^b leaves of the top layer: P and SK.prf, its
    leaves, the nodes above them, and a surrogate and a node per level above the kept subtree."""
    return KEYS + 2**b * LEAF + (2**b - 1) * NODE + (derive(TOP - b) if b < TOP else 0) + (TOP - b) * NODE


def keygen_calls(b):
    """Hash calls of the same key generation: one derivation of P and SK.prf from SK.seed, per leaf one derivation
    of its chain starts, a call per chain step and the one-time public key, a call per node, a surrogate and a node per
    level above the kept subtree."""
    leaf = 1 + CHAINS * (CHAIN_LENGTH - 1) + 1
    return 1 + 2**b * leaf + (2**b - 1) + (1 if b < TOP else 0) + (TOP - b)


def state_bytes(b):
    """Bytes of tree nodes the signer keeps (Scheme/Spec.lean, `SecretKey`): every node of its kept subtree,
    2^(b + 1) - 1 of them, and the TOP - b surrogates above it."""
    return (2 ** (b + 1) - 1 + TOP - b) * N


def grind(b):
    """Expected permutations of grinding the randomizer into the kept subtree of the top layer."""
    return 2 ** (TOP - b) * DIGEST


def sign(b):
    """Expected permutations of one signature of a key that keeps 2^b leaves of the top layer: the randomizer, the
    grinding (a digest per attempt), the FORS instance, the two lower trees rebuilt and a WOTS+C signature per layer.
    The path in the kept subtree is read from the signer's state (`state_bytes`)."""
    return RND + grind(b) + FORS_SIGN + LOWER_TREES + len(LAYERS) * WOTS_SIGN


# ---------------------------------------------------------------- the EVM

# verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig): selector, P, root, the 40-byte message in two
# words (m1 left-aligned), offset, length; then the signature, padded to 32 bytes
CALLDATA_HEAD = 4 + 32 + 32 + 32 + 32 + 32 + 32
CALLDATA = CALLDATA_HEAD + -(-SIZE // 32) * 32


def execution_gas():
    """Worst-case gas of a warm call from a contract on Cancun, computed by `evm/gen.py --measure` (evm/gas.json)."""
    return json.load(open(os.path.join(HERE, "..", "evm", "gas.json")))["execution_gas"]


# ---------------------------------------------------------------- output


def main():
    print(f"leanSPHINCS: {BITS} bits (single-user, classical random permutation model), hash values of {N} bytes; layers {' + '.join(map(str, LAYERS))} = {HEIGHT}, "
          f"FORS {FORS_TREES}x{FORS_HEIGHT}, WOTS+C {CHAINS} chains of length {CHAIN_LENGTH}, T = {TARGET_SUM} "
          f"({TRIES:,.0f} counters expected)")
    print(f"signature {SIZE:,} bytes; verification {VERIFY} Keccak-f permutations in {VERIFY_CALLS} hash calls")
    print(f"EVM: calldata {CALLDATA:,} bytes, execution at most {execution_gas():,} gas for any input on Cancun (warm call; add 2,500 for a cold one)")
    for p in PROFILES:
        b = p["kept"]
        print(f"{p['name']}, 2^{b} top leaves: {LIMITS[b]:,} signing requests per key at {BITS} bits (proved in Lean); "
              f"key generation {keygen(b):,} permutations in {keygen_calls(b):,} hash calls; "
              f"signing {math.ceil(sign(b)):,} (grinding {grind(b):,}, lower trees {LOWER_TREES:,}), "
              f"keeping {state_bytes(b):,} bytes of tree nodes")


if __name__ == "__main__":
    main()
