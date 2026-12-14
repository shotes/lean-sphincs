#!/usr/bin/env python3
"""The EVM verifier of leanSPHINCS, its test vectors and its measured gas.

    python3 scripts/check.py --write   writes src/LeanSphincs.sol and test/LeanSphincs.t.sol (needs pycryptodome)
    python3 evm/gen.py --measure       runs `forge test` and writes gas.json

The scheme is sphincs.py's: hash values of 20 bytes, FORS of 17 trees of height 10, three layers of
trees of heights 5, 5 and 20 (bottom first) of WOTS+C keys of 40 chains of length 16 whose digits sum to 375,
messages of 40 bytes, signatures of 6,772 bytes. Every key and signature here is made and checked by sphincs.py,
run with pycryptodome's Keccak-256 and hashlib's SHAKE256 in place of its pure-Python sponge.

src/LeanSphincs.sol is the verifier, `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes sig)`, in
inline assembly, the parameters as literals and the loops unrolled (`verifier_source` explains its memory and its
code). The public key P || root is two words, P and the root at the start of theirs, whose 12 low bytes must be
zero; the message is two words, m0 its bytes 0 to 31 and m1 its bytes 32 to 39 at the start of their word, whose 24
low bytes must be zero: a key and a message have one encoding. A bad signature gives false; bad calldata reverts.

test/LeanSphincs.t.sol is a Foundry test. It checks valid signatures, of two keys and two messages each, and one
whose bottom one-time key signs at the second counter whose digits sum to the target (the signer takes the first; a
verifier accepts any), logs the gas of one verification, and checks that tampered calls are rejected: a bit of every
byte of the signature, every bit of the key, the message and the counters, other lengths, signatures whose
one-time key on each layer signs at a sum one below and one above the target, and signatures made for a root that
differs in one bit, a bit in each of its bytes. It also checks the verifier's sum of the digits of a WOTS+C code
against a plain sum, on edge patterns. The standard-profile keys keep only the first 2^10 leaves of the top tree (a
verifier does not depend on the profile), so bits 10 to 19 of their top leaf are zero; four additional vectors sign at
fixed top-tree leaves (0xfffff, 0xaa555, 0x55aaa, 0x80000) using single-leaf keys so every bit of the top leaf is
exercised as both 0 and 1. Each valid call is also made in the other encodings that the ABI decoder takes, and is
accepted: the signature 32 bytes further on (the offset word 0xc0), a padding byte set, a byte after the padding.

The verifier's gas is measured on Cancun for a warm call from a contract (a cold account adds 2,500):
a call whose three digit sums are T has constant cost plus a per-digit branch cost in `chain()`, so `--measure` runs
it on GAS_SAMPLE signatures, fits the exact per-digit costs (verifying zero residual on every sample), and maximizes
over all valid WOTS+C digit vectors summing to T to obtain the exact worst-case upper bound (gas.json). Any other
call stops earlier: at once for another length, and before the chains of the first layer whose sum is not T. So the
bound holds for every input; `--measure` also checks it on calls whose sum on one layer is the least of
INVALID_COUNTERS counters (the most chain steps a rejected call could otherwise run).
"""

from fractions import Fraction
import hashlib
import json
import os
import re
import subprocess
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, "..", "scripts")]
import scheme
import sphincs

calls = 0       # the Keccak-256 calls sphincs.py has made


def H(data):
    return keccak.new(digest_bits=256, data=data).digest()


def counted(data):
    global calls
    calls += 1
    return H(data)


# sphincs.py's two sponges, fast: its functions look these names up at every call
sphincs.keccak256 = counted
sphincs.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)

N, K, A, V, W, T, LAYERS = sphincs.N, sphincs.K, sphincs.A, sphincs.V, sphincs.W, sphincs.T, sphincs.LAYERS    # the layers bottom first
assert (N, K, A, V, W, T, LAYERS[::-1], sphincs.MSG_LEN, sphincs.SIG) == (scheme.N, scheme.FORS_TREES, scheme.FORS_HEIGHT,
    scheme.CHAINS, scheme.CHAIN_LENGTH, scheme.TARGET_SUM, scheme.LAYERS, scheme.MESSAGE, scheme.SIZE)


def ones(lane, count):
    """`count` ones, one at the bottom of each lane of `lane` bits."""
    return sum(1 << (lane * i) for i in range(count))


def digit_sum4():
    """The sum of the 40 digits of 4 bits, the first 160 bits of the word `digits`, in lanes: the Yul statements
    that set `d`, the Yul expression of the sum, and the same computation in Python, over 256-bit words.

    No lane carries, for any word. The 160 bits are shifted down; a first fold adds the two digits of each lane of 8
    bits (the digits 2i and 2i + 1), at most 2 x 15 = 30 < 2^8; a second adds the two 8-bit lanes of each lane of
    16 bits (four digits), at most 60 < 2^16. The product by the sum of 2^(16 j), j < 10, holds in its lane m the
    sum of lanes 0 to m: at most 40 x 15 = 600 < 2^16, so no partial sum reaches the lane above, and its top lane
    (bits 144 to 159) is the sum of all the digits; the product is taken mod 2^256, which drops only bits above
    that lane."""
    m8, m16, one, top = ones(8, V // 2) * 15, ones(16, V // 4) * 255, ones(16, V // 4), 4 * V - 16
    fold = ["let d := shr(%d, digits)" % (256 - 4 * V),
            "d := add(and(d, %#x), and(shr(4, d), %#x))" % (m8, m8),
            "d := add(and(d, %#x), and(shr(8, d), %#x))" % (m16, m16)]

    def py(digits):
        word = (1 << 256) - 1
        d = digits >> (256 - 4 * V)
        d = ((d & m8) + ((d >> 4) & m8)) & word
        d = ((d & m16) + ((d >> 8) & m16)) & word
        return (((d * one) & word) >> top) & 0xffff
    return fold, "and(shr(%d, mul(d, %#x)), 0xffff)" % (top, one), py


def digit_patterns():
    """Words to check the sum of the digits on: for each lane of two digits, its 256 values, the other digits all
    0, all 15, alternately 15 and 0, or those of a hash, the 96 bits past the code all 0 or all 1; and words of
    hashes."""
    tail = (1 << (256 - 4 * V)) - 1
    code = ~tail & ((1 << 256) - 1)
    bases = [0, code, sum(15 << (252 - 4 * i) for i in range(0, V, 2))] + [int.from_bytes(H(bytes([i])), "big") for i in range(2)]
    for base in bases:
        for word in (base & code, (base & code) | tail):
            for at in range(248, 248 - 4 * V, -8):          # the lane of two digits at bit `at`
                for xy in range(256):
                    yield (word & ~(255 << at)) | (xy << at)
    for i in range(4096):
        yield int.from_bytes(H(b"digits" + i.to_bytes(4, "big")), "big")


def chain_tree(step, last, unchanged):
    """The body of the function `chain(d, v)`, x being the top 4 bits of the word d (the code shifted left to the
    chain's digit): a test `lt(d, k << 252)`, x < k whatever the bits below, splits the digits, the lower part
    running in the `if` and leaving the function, the upper part after it; the leaf of a digit x runs the steps
    x, ..., 14 with constant positions: `step` for all but the last, `last` for the step 14, whose hash is the
    chain's end; the leaf of digit 15 (no step) is `unchanged`. The splits make the expected number of tests least,
    the digits weighted by their law in a codeword of sum T (the law of one of 40 digits whose sum is T)."""
    weight = [scheme.n_sum(V - 1, W, T - x) for x in range(W)]
    best = {}

    def cost(a, b):                             # (expected tests times the total weight, the split)
        if b - a == 1:
            return 0, None
        if (a, b) not in best:
            best[a, b] = min((cost(a, k)[0] + cost(k, b)[0] + sum(weight[a:b]), k) for k in range(a + 1, b))
        return best[a, b]

    def emit(a, b, pad):
        if b - a == 1:
            if a == W - 1:
                return pad + unchanged + "\n"
            return "".join(pad + (step(j) if j < W - 2 else last(j)) + "\n" for j in range(a, W - 1))
        k = cost(a, b)[1]
        return "%sif lt(d, %#x) {\n%s%s    leave\n%s}\n%s" % (pad, k << 252, emit(a, k, pad + "    "), pad, pad, emit(k, b, pad))
    return emit(0, W, " " * 16).rstrip("\n")


def verifier_source():
    """The Solidity source of the verifier: inline assembly, loops unrolled.

    Memory: P at 0x00, the 22-byte address after it at 0x14 (sphincs.py's `adrs`: the layer at 0x14, the tree at
    0x15, the type at 0x1d, the key pair at 0x1e, the two words at 0x22 and 0x26), the payload after that at 0x2a,
    so a chain step or a FORS leaf hashes 0x3e bytes from 0 (P, the address and one hash value) and a node 0x52
    (two hash values).

    A hash value stays a 32-byte word whose first 20 bytes count: `mstore(0x2a, h)` puts it where the next hash
    reads it (the 12 bytes written after it are either overwritten or past the hashed length), so no value is
    shifted or masked.

    An address is written whole (one `mstore`) or by its low bytes (below): the chain at 0x25, the step at
    0x29. Whole, it is the 22 low bytes of a word written at 0x0a, a word that ends where the payload starts: the
    write never touches a payload, whether the payload is in place or not, and leaves nothing after the address.
    Its 10 high bytes fall on the bytes 10 to 19 of P, so the word carries them (`tail`, taken from P once, by two
    shifts that drop the rest of the word P) and writes them again. The bytes 0 to 9 of P stay from the 32-byte
    write of P, and the address covers what that write left after P's 20 bytes. The word is tail | layer << 168 |
    tree << 104 | type << 96 | key pair << 64 | word << 32 | word, assembled by `or`, without masks: each field
    fits its place. (Written at 0x14, the word would run 10 bytes into the payload: every address would have to be
    written before its payload, and the index of a node, the last field, shifted at every node.)

    A low byte x at `a` is written as the word x << 248 at `a`, before the bytes after `a` are: the word sets `a`
    to x and the 31 bytes after it to zero, which the writes that follow cover (the chain's word zeroes the step's
    3 high bytes, as they must be, and the value; the step's word zeroes the value, which is written next).

    A node of a path hashes the value and its sibling, the value on the left or on the right by the low bit of
    its index. Each block of a path stores the hash of the level below as a word at the value's place (the first
    block stores the value it is given), copies the sibling from the calldata, 20 bytes exactly, on the other side
    (on the right it overwrites the tail of the value; on the left the tail of the value is past the hashed
    length), shifts the index and writes the parent's address; the function ends with the hash of the top node.
    The place of the value is read in a constant, `byte(bit, 0x2a3e...)`, and the sibling's is their sum minus
    it: 6 gas for the place, where a multiplication by 20 and an addition would take 14.

    The digest input is R | P | root | 0x00 | 18 | the context | m at 0x00, 0x14, 0x28, 0x3c and 0x50: R (the
    first word of the signature), P and the root are words written in that order, each over the tail of the one
    before, then the 20 bytes of the frame (one constant word at 0x3c), m0 at 0x50 and m1 at
    0x70; 0x78 bytes are hashed, and P is then written back at 0. The input runs 24 bytes into the region of the
    one-time key at 0x60 (with the tail of m1, to 0x90), which is written only
    afterwards: its P, its address and its first chain end cover 0x60 to 0xaa. The digest is read as sphincs.py's
    `digest` reads it: FORS index c is its bits 10c to 10c + 9 (bit 0 the most significant), the bottom tree the low
    25 bits of its bytes 22 to 25, the leaf of that tree the low 5 bits of its byte 26.

    Two regions: the scratch space above, up to 0x60 (after the digest, the last byte written is at 0x5d, the tail
    of a value on the right of a node), and from LEAF on, one buffer: the input of the FORS key (P | ADRS | the
    roots, at ROOTS, which is LEAF), written and hashed first, then the input of each one-time key (P | ADRS | the
    chain ends). In both the address is written as it is above, a word 10 bytes into the region, after the
    region's P. Roots and chain ends are stored as words at steps of 20 bytes, each over the tail of the one before.
    The FORS key's input is hashed before any one-time key is written. A one-time key writes every byte it hashes
    (the 20 bytes of P, its address and its 40 chain ends, to 0x3aa) except bytes 0 to 9 of P, which the write of P
    before the FORS key left there, so no byte of the FORS key's roots, or of an earlier one-time key's ends, is
    hashed. A word stores 32 bytes but a hash reads 20 of each: the bytes a word stores past its 20 are past the
    hashed length or are overwritten by the next write before any hash reads them.

    The chain's byte of the address is set, and the function `chain(d, v)` runs the steps from the chain's digit on
    the chain value v, read from the calldata as a word, and returns the chain's end, which the caller stores in
    the leaf's input (a digit of 15 runs no step and returns v as it is, writing nothing). `chain` is a tree of
    comparisons of the digit whose leaves run the steps left with their positions as constants (`chain_tree`: 3.9
    tests a chain on average, and one copy of the steps instead of one per chain). The value stays on the stack: a
    step writes its position's byte, then the value at the payload, then hashes; the last step returns its hash.

    The digits of a WOTS+C code are the first 160 bits of its encoding hash (Keccak-256, before any truncation),
    most significant digit first; their sum is taken in lanes over the whole code (`digit_sum4`), which the test
    checks against a plain sum. `wots` returns the leaf, and returns false from the call when the sum is not T,
    before any chain: the chains of a code of sum s run 600 - s steps, more than a codeword's 225 when s < T, so
    running them first would make a rejected call dearer than any accepted one.

    The 12 low bytes of the words P and root must be zero: those of the root because the root computed, masked to
    its 20 bytes, is compared with the whole word; those of P by one `shl` in the result. The 24 low bytes of m1
    must be zero too, by one `shl` in the result. (None enters a hash: the root's are written over by the frame,
    P's by the root, m1's lie past the hashed length, P at 0 is followed by an address, and `tail` keeps none.)"""
    AD, PL = N, N + 22                          # where the address and the payload start
    AW = PL - 32                                # where the word of an address is written: the address is its 22 low bytes
    STEP, NODE = PL + N, PL + 2 * N             # the bytes hashed by a chain step or a FORS leaf, and by a node
    LEAF = 0x60                                 # the buffer: P | ADRS(FORS_ROOTS) | the roots, then P | ADRS(WOTS_PK) | the chain ends
    ROOTS = LEAF                                # the FORS key's input, written and hashed before the one-time keys'
    assert AW >= 0 and LEAF >= NODE - N + 32 and ROOTS + PL + N * K <= LEAF + PL + N * V
    # each field of an address fits its place: the layer and the type a byte, the tree 8 bytes, the others 4; the
    # chain and the step, set by their low byte, a byte
    assert max(len(LAYERS), V, W) <= 256 and max(sphincs.WOTS_PK, sphincs.TREE, sphincs.FORS_TREE, sphincs.FORS_ROOTS, sphincs.ENCODING) < 256
    assert sum(LAYERS[1:]) <= 64 and max(LAYERS) <= 32 and K << A <= 2**32
    md = (K * A + 7) // 8
    tree_bits, leaf_bits = sum(LAYERS[1:]), LAYERS[0]
    tb, lb = (tree_bits + 7) // 8, (leaf_bits + 7) // 8
    assert md + tb + lb <= 32
    fail = "{ mstore(0, 0) return(0, 32) }"

    def step(j):
        return "mstore(%#x, %#x) mstore(%#x, v) v := keccak256(0, %#x)" % (AD + 21, j << 248, PL, STEP)

    def last(j):
        return "mstore(%#x, %#x) mstore(%#x, v) h := keccak256(0, %#x)" % (AD + 21, j << 248, PL, STEP)

    chains = ""
    for i in range(V):                          # the code shifted left to the chain's digit
        chains += f"""                {{
                    mstore({AD + 17:#x}, {i << 248:#x})
                    mstore({LEAF + PL + N * i:#x}, chain({"shl(%d, digits)" % (4 * i) if i else "digits"}, calldataload(add(p, {4 + N * i}))))
                }}
"""

    STEP_HASH, NODE_HASH = f"keccak256(0, {STEP:#x})", f"keccak256(0, {NODE:#x})"

    def level(index, z, offset, value):
        # `b`: where the value goes, the payload's first or second place; the sibling goes to the other. `value`: the
        # hash of the level below, stored at once: the block writes the value, the sibling and the parent's address.
        return f"""                {{
                    let b := byte(and({index}, 1), {(PL << 8 | PL + N) << 240:#x})
                    mstore(b, {value})
                    calldatacopy(sub({2 * PL + N:#x}, b), add(p, {offset}), {N})
                    {index} := shr(1, {index})
                    mstore({AW:#04x}, or(or(base, {z << 32:#x}), {index}))
                }}
"""

    fold, total, py = digit_sum4()
    fold = ("\n" + " " * 20).join(fold)
    assert all(py(x) == sum((x >> (252 - 4 * i)) & 15 for i in range(V)) for x in digit_patterns())
    paths = ""
    for height in sorted(set(LAYERS)):
        paths += f"""
            /// The root of a tree of height {height} from its leaf `e` (hash `h`) and the path at `p`; `base` is its TREE address.
            function path{height}(h0, e, p, base) -> h {{
{"".join(level("e", z, N * (z - 1), "h0" if z == 1 else NODE_HASH) for z in range(1, height + 1))}                h := {NODE_HASH}
            }}
"""
    trees = ""
    for c in range(K):
        trees += "            mstore(%#x, fors(or(%#x, and(shr(%d, d0), %#x)), base, add(p, %d)))\n" % (
            ROOTS + PL + N * c, c << A, 256 - A * (c + 1), (1 << A) - 1, N + N * (A + 1) * c)
    at = N + N * (A + 1) * K
    layer_code = ""
    for layer, height in enumerate(LAYERS):
        if layer:
            layer_code += f"""            leaf := and(tree, {(1 << height) - 1:#x})
            tree := shr({height}, tree)
            lay := or(or(tail, {layer << 168:#x}), shl(104, tree))
"""
        layer_code += f"""            let w{layer} := wots(h, add(p, {at}), or(lay, shl(64, leaf)))
            h := path{height}(w{layer}, leaf, add(p, {at + 4 + N * V}), or(lay, {sphincs.TREE << 96:#x}))
"""
        at += 4 + N * V + N * height
    assert at == sphincs.SIG
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py. {scheme.BITS} bits (hash values of {N} bytes), layers of heights {" + ".join(map(str, LAYERS[::-1]))} (top first), FORS {K}x{A}; WOTS+C {V} chains of length {W}, target sum {T}.
pragma solidity 0.8.39;

/// Verifies a {sphincs.SIG}-byte signature. `P` and `root` are the halves of the public key, {N} bytes each, at the start of
/// their words: the {32 - N} bytes after them must be zero, or the signature is rejected.
/// The message m is {sphincs.MSG_LEN} bytes: `m0` its bytes 0 to 31, `m1` its bytes 32 to {sphincs.MSG_LEN - 1} at the start of their word, whose
/// {64 - sphincs.MSG_LEN} low bytes must be zero, or the signature is rejected.
contract LeanSphincs {{
    function verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig) external pure returns (bool) {{
        assembly {{
            // Memory: P at 0x00, the address at {AD:#x}, the payload from {PL:#x} (see evm/gen.py). An address is the 22 low
            // bytes of a word written at {AW:#04x}, whose 10 high bytes are the bytes {AW} to {N - 1} of P. The block uses memory
            // from 0 without allocating, free-memory pointer included, and always ends in `return`: not to be inlined.
            // {LEAF:#x}: the input of the FORS key, then of each one-time leaf (the same buffer).

            /// The root of the FORS tree of the leaf of tree index `t`, whose secret and path are at `p`.
            function fors(t, base, p) -> h {{
                mstore({PL:#x}, calldataload(p))
                mstore({AW:#04x}, or(base, t))
{"".join(level("t", z, N * z, STEP_HASH if z == 1 else NODE_HASH) for z in range(1, A + 1))}                h := {NODE_HASH}
            }}


            /// The steps of a chain from position x, the top 4 bits of `d`, to its end `h`: the value `v`, the
            /// address at {AD:#x}.
            function chain(d, v) -> h {{
{chain_tree(step, last, "h := v")}
            }}

            /// The leaf of the WOTS+C key of address `base` from its signature of `M` at `p`. The call returns
            /// false, before any chain, if the digits do not sum to {T}.
            function wots(M, p, base) -> h {{
                mstore({AW:#04x}, or(base, {sphincs.ENCODING << 96:#x}))
                mstore({PL:#x}, M)
                calldatacopy({STEP:#x}, p, 4)
                let digits := keccak256(0, {STEP + 4:#x})
                mstore({LEAF + AW:#x}, or(base, {sphincs.WOTS_PK << 96:#x}))
                mstore({AW:#04x}, base)
                {{
                    {fold}
                    if iszero(eq({total}, {T})) {fail}
                }}
{chains}
                h := keccak256({LEAF:#x}, {PL + N * V})
            }}
{paths}
            if iszero(eq(sig.length, {sphincs.SIG})) {fail}
            let p := sig.offset
            // the digest: keccak256(R | P | root | 0x00 | {len(sphincs.CONTEXT)} | context | m), m the {sphincs.MSG_LEN} bytes of m0 and m1's first {sphincs.MSG_LEN - 32}
            mstore(0x00, calldataload(p))
            mstore({N:#x}, P)
            mstore({2 * N:#x}, root)
            mstore({3 * N:#x}, {int.from_bytes(sphincs.FRAME.ljust(32, bytes(1)), "big"):#x})
            mstore({3 * N + len(sphincs.FRAME):#x}, m0)
            mstore({3 * N + len(sphincs.FRAME) + 32:#x}, m1)
            let d0 := keccak256(0, {3 * N + len(sphincs.FRAME) + sphincs.MSG_LEN:#x})
            mstore(0x00, P)
            let tree := and(shr({256 - 8 * (md + tb)}, d0), {(1 << tree_bits) - 1:#x})
            let leaf := and(shr({256 - 8 * (md + tb + lb)}, d0), {(1 << leaf_bits) - 1:#x})
            let tail := shl(176, shr({256 - 8 * N}, P))            // the bytes {AW} to {N - 1} of P, above every address
            let lay := or(tail, shl(104, tree))          // layer 0, the bottom tree
            // FORS, at the address of the bottom one-time key
            mstore({LEAF:#x}, P)
            mstore({ROOTS + AW:#x}, or(lay, or({sphincs.FORS_ROOTS << 96:#x}, shl(64, leaf))))
            let base := or(lay, or({sphincs.FORS_TREE << 96:#x}, shl(64, leaf)))
{trees}            let h := keccak256({ROOTS:#x}, {PL + N * K})
{layer_code}            mstore(0, and(eq(and(h, {((1 << 8 * N) - 1) << (256 - 8 * N):#x}), root), iszero(or(shl({8 * N}, P), shl({8 * (sphincs.MSG_LEN - 32)}, m1)))))
            return(0, 32)
        }}
    }}
}}
"""


# Solidity, in a test contract whose verifier is `v`: a call to it, its answer and its gas.
RUN = """    function run(bytes memory cd) internal view returns (bool ok, uint256 used) {
        address a = address(v);
        uint256 g = gasleft();
        assembly {
            let success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            ok := and(success, mload(0))
        }
        used = g - gasleft();
    }
"""


def test_source(vectors, rejected):
    """The test of the verifier. `vectors` (accepted) and `rejected`: (label, pk, m, signature), pk being P || root
    and m 40 bytes."""
    at_sig = scheme.CALLDATA_HEAD               # 196: the selector, P, the root, m0, m1, the offset and the length
    pad = -sphincs.SIG % 32                     # the zero bytes after the signature, to a whole word
    assert pad > 0

    def words(pk, m):                           # P, root, m0, m1: each at the start of its word
        return ", ".join("0x" + x.ljust(32, bytes(1)).hex() for x in (pk[:N], pk[N:], m[:32], m[32:]))
    cases = ""
    for label, pk, m, sig in vectors:
        cases += f"""
    function test_{label}() public {{
        check("{label}", {words(pk, m)},
            hex"{sig.hex()}");
    }}
"""
    for label, pk, m, sig in rejected:
        cases += f"""
    function test_{label}() public view {{
        refused(abi.encodeCall(v.verify, ({words(pk, m)},
            hex"{sig.hex()}")), "{label}: accepted");
    }}
"""
    counters, at = [], N + N * (A + 1) * K      # where the counter of each layer is in a signature
    for height in LAYERS:
        counters.append(at)
        at += 4 + N * V + N * height
    fold, total, _ = digit_sum4()
    fold = ("\n" + " " * 12).join(fold)
    return f"""// SPDX-License-Identifier: MIT OR Apache-2.0
// Generated by evm/gen.py.
pragma solidity 0.8.39;

import {{LeanSphincs}} from "../src/LeanSphincs.sol";

contract LeanSphincsTest {{
    event log_named_uint(string key, uint256 val);

    LeanSphincs v = new LeanSphincs();

{RUN}
    /// The call returns false: it neither returns true nor reverts.
    function refused(bytes memory cd, string memory what) internal view {{
        address a = address(v);
        bool success;
        uint256 size;
        uint256 value;
        assembly {{
            mstore(0, 1)
            success := staticcall(gas(), a, add(cd, 32), mload(cd), 0, 32)
            size := returndatasize()
            value := mload(0)
        }}
        require(success, string.concat(what, " (the call reverts)"));
        require(size == 32 && value == 0, what);
    }}

    /// The call with one bit of its calldata flipped (byte `pos`, bit `bit`) is rejected.
    function flipped(bytes memory cd, uint256 pos, uint256 bit) internal view {{
        cd[pos] ^= bytes1(uint8(1 << bit));
        refused(cd, "a tampered call is accepted");
        cd[pos] ^= bytes1(uint8(1 << bit));
    }}

    function check(string memory label, bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes memory sig) internal {{
        bytes memory cd = abi.encodeCall(v.verify, (P, root, m0, m1, sig));
        (bool ok,) = run(cd);                      // warms the account
        require(ok, "a valid signature is rejected");
        uint256 used;
        (ok, used) = run(cd);
        require(ok);
        uint256 zeros;
        for (uint256 i = 0; i < cd.length; i++) if (cd[i] == 0) zeros++;
        emit log_named_uint(string.concat(label, ": signature bytes"), sig.length);
        emit log_named_uint(string.concat(label, ": calldata bytes"), cd.length);
        emit log_named_uint(string.concat(label, ": calldata zero bytes"), zeros);
        emit log_named_uint(string.concat(label, ": execution gas (call, warm)"), used);
        // the calldata: selector, P at 4, root at 36, m0 at 68, m1 at 100, offset at 132, length at 164, the
        // signature at 196
        // every bit of P, of the root, of m0 and of m1: for P and the root, of their {N} bytes and of the {32 - N} that
        // must be zero; for m1, of its {sphincs.MSG_LEN - 32} bytes and of the {64 - sphincs.MSG_LEN} that must be zero
        for (uint256 i = 0; i < 1024; i++) flipped(cd, 4 + i / 8, i % 8);
        // the {32 - N} low bytes of P, of the root, the {64 - sphincs.MSG_LEN} low bytes of m1, of every nonempty subset of the three:
        // anything but zero is rejected
        for (uint256 which = 1; which < 8; which++) {{
            bytes32 low = bytes32(uint256(type(uint{8 * (32 - N)}).max));
            bytes32 lowM = bytes32(uint256(type(uint{8 * (64 - sphincs.MSG_LEN)}).max));
            refused(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m0,
                which & 4 != 0 ? m1 | lowM : m1, sig)), "a key or message with low bytes set is accepted");
            for (uint256 i = {sphincs.MSG_LEN - 32}; i < 32; i++) {{
                if (which & 4 == 0 && i < {N}) continue;     // no low byte of the key at i: nothing is set
                lowM = bytes32(uint256(0x5a) << (8 * (31 - i)));
                low = i < {N} ? bytes32(0) : lowM;
                refused(abi.encodeCall(v.verify, (which & 1 != 0 ? P | low : P, which & 2 != 0 ? root | low : root, m0,
                    which & 4 != 0 ? m1 | lowM : m1, sig)), "a key or message with a low byte set is accepted");
            }}
        }}
        for (uint256 i = 0; i < sig.length; i++) flipped(cd, {at_sig} + i, i % 8);            // a bit of every byte
        uint256[{len(counters)}] memory counters = [uint256({counters[0]}), {", ".join(map(str, counters[1:]))}];
        for (uint256 c = 0; c < counters.length; c++) {{
            for (uint256 i = 0; i < 32; i++) flipped(cd, {at_sig} + counters[c] + i / 8, i % 8);   // every bit of a counter
        }}
        (ok,) = run(cd);
        require(ok);
        // other encodings of the call, which the ABI decoder takes: the signature 32 bytes further on (the offset
        // word 0xc0, and a word that nothing reads before the length), a padding byte set, a byte after the padding
        (ok,) = run(bytes.concat(abi.encodeWithSelector(v.verify.selector, P, root, m0, m1, uint256(0xc0),
            type(uint256).max), abi.encode(sig.length), sig, new bytes({pad})));
        require(ok, "a valid signature at another offset is rejected");
        cd[{at_sig} + sig.length] = 0x01;
        (ok,) = run(cd);
        require(ok, "a valid signature with a padding byte set is rejected");
        cd[{at_sig} + sig.length] = 0x00;
        (ok,) = run(bytes.concat(cd, hex"01"));
        require(ok, "a valid signature with a byte after the padding is rejected");
        // other lengths, the bytes of the call left as they are: the length word alone, one less and one more
        // (the length is the word before the signature, at {at_sig - 32} of the calldata)
        uint256 len = sig.length;
        assembly {{
            mstore(add(cd, {at_sig}), sub(len, 1))
        }}
        refused(cd, "a signature declared one byte shorter is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), add(len, 1))
        }}
        refused(cd, "a signature declared one byte longer is accepted");
        assembly {{
            mstore(add(cd, {at_sig}), len)
        }}
        (ok,) = run(cd);
        require(ok);
        // and re-encoded: one byte more, one byte less
        refused(abi.encodeCall(v.verify, (P, root, m0, m1, bytes.concat(sig, hex"00"))), "a longer signature is accepted");
        assembly {{
            mstore(sig, sub(mload(sig), 1))
        }}
        refused(abi.encodeCall(v.verify, (P, root, m0, m1, sig)), "a shorter signature is accepted");
    }}
{cases}
    /// The sum of the digits as the verifier takes it (evm/gen.py: digit_sum4).
    function lanes(uint256 digits) internal pure returns (uint256 total) {{
        assembly {{
            {fold}
            total := {total}
        }}
    }}

    /// The sum of the {V} digits of 4 bits, the first {4 * V} bits of the word, one by one.
    function plain(uint256 digits) internal pure returns (uint256 total) {{
        for (uint256 i = 0; i < {V}; i++) total += (digits >> (256 - 4 * (i + 1))) & 15;
    }}

    /// For each lane of two digits (2i and 2i + 1), its 256 values, the other digits all 0, all 15, alternately
    /// 15 and 0, or those of two hashes, the {256 - 4 * V} bits past the code all 0 or all 1; and 4,096 words of hashes.
    function test_digit_sum() public pure {{
        uint256 code = ((uint256(1) << {4 * V}) - 1) << {256 - 4 * V};
        uint256 alternate;
        for (uint256 i = 0; i < {V}; i += 2) alternate |= uint256(15) << (256 - 4 * (i + 1));
        uint256[5] memory bases = [uint256(0), code, alternate, uint256(keccak256("base0")), uint256(keccak256("base1"))];
        for (uint256 b = 0; b < bases.length; b++) {{
            for (uint256 tail = 0; tail < 2; tail++) {{
                uint256 word = (bases[b] & code) | (tail == 0 ? 0 : (uint256(1) << {256 - 4 * V}) - 1);
                for (uint256 lane = 0; lane < {V // 2}; lane++) {{
                    uint256 shift = 256 - 8 * (lane + 1);
                    uint256 cleared = word & ~(uint256(255) << shift);
                    for (uint256 xy = 0; xy < 256; xy++) {{
                        uint256 w = cleared | (xy << shift);
                        require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
                    }}
                }}
            }}
        }}
        for (uint256 i = 0; i < 4096; i++) {{
            uint256 w = uint256(keccak256(abi.encode(i)));
            require(lanes(w) == plain(w), "the sum of the digits in lanes differs");
        }}
    }}
}}
"""


def message(tag, j):
    """40 bytes of hashes: message `j` (bytes) of the series `tag`."""
    return (H(tag + j) + H(tag + b", end" + j))[:sphincs.MSG_LEN]


def sign_vector(sk, m):
    sig = sphincs.sign(sk, m)
    if sig is None:
        raise RuntimeError("reference signing failed while generating a test vector")
    return sig


def sources():
    """Signs the vectors: the sources of the verifier and of its test."""
    # Accepted: signatures of two keys, two messages each.
    vectors = []
    for key, seed in enumerate((bytes([9]) * 32, bytes([7]) * 32)):
        pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
        for j in (2 * key, 2 * key + 1):
            m = message(b"message", bytes([j]))
            sig = sign_vector(sk, m)
            before = calls
            assert sphincs.verify(pk, m, sig) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_key%d_%d" % (key, j), pk, m, sig))

    # Rejected: of the second key and its last message.
    S, P, prf, root, b, kept, surrogates = sk
    rejected = []
    # Each layer's one-time key signs at a sum next to the target (one above is the direction of a forgery), which
    # only that layer's sum check rejects: the valid signature, that layer's WOTS+C signature made again at that sum.
    index, indices = sphincs.digest(sig[:N], P, root, m)
    at = N + K * (A + 1) * N                    # where the bottom one-time signature starts
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        starts = sphincs.wots_secrets(P, S, layer, tree, leaf)

        def resigned(total, c):
            """The valid signature, this layer's WOTS+C signature made again at the first counter from `c` whose
            digits sum to `total`."""
            while sum(x := sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))) != total:
                c += 1
            wots = sphincs.be32(c) + b"".join(sphincs.chain(P, layer, tree, leaf, i, starts[i], 0, x[i]) for i in range(V))
            return sig[:at] + wots + sig[at + len(wots):]

        assert resigned(T, 0) == sig            # the signer's counter is the least that reaches the target
        for name, total in (("below", T - 1), ("above", T + 1)):
            off_sum = resigned(total, 0)
            assert not sphincs.verify(pk, m, off_sum) and len(off_sum) == sphincs.SIG
            rejected.append(("python_sum_%s_layer%d" % (name, layer), pk, m, off_sum))
        if layer == 0:
            # Accepted, of the same key and message: the bottom one-time key signs at the target sum, at the next
            # counter after the signer's that reaches it. The signer takes the least such counter, but the verifier
            # checks only the sum: a verifier that demands the least rejects a valid signature.
            second = resigned(T, int.from_bytes(sig[at:at + 4], "big") + 1)
            before = calls
            assert second != sig and sphincs.verify(pk, m, second) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_second_counter", pk, m, second))
            # And at the first counter from 0xfedcba98 that reaches it, whose four bytes are distinct and not 0. The
            # counters of the other vectors are below 2^16: their two high bytes are 0, so a verifier that swaps those
            # two bytes passes the other tests, the tampering included.
            spread = resigned(T, 0xfedcba98)
            counter = spread[at:at + 4]
            before = calls
            assert len(set(counter)) == 4 and 0 not in counter
            assert sphincs.verify(pk, m, spread) and calls - before == scheme.VERIFY_CALLS
            vectors.append(("python_counter_" + counter.hex(), pk, m, spread))
        wots = sig[at:at + 4 + V * N]
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        assert M is not None
        at += len(wots)
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root and at == sphincs.SIG
    # The key (P, the root with one bit flipped), signed as that key (the digest takes the other root), which only
    # the comparison with the root rejects: a bit in every byte of the root, and its last.
    for bit in sorted({8 * byte + byte % 8 for byte in range(N)} | {8 * N - 1}):
        other = (int.from_bytes(root, "big") ^ (1 << bit)).to_bytes(N, "big")
        forged = sign_vector((S, P, prf, other, b, kept, surrogates), m)
        assert not sphincs.verify(P + other, m, forged)
        rejected.append(("python_root_bit%d" % bit, P + other, m, forged))

    # Accepted: single-leaf top-tree keys at fixed top-tree leaves >= 2^10 (standard keys only use leaves < 2^10,
    # leaving bits 10-19 always 0). Together these exercise every bit 10-19 as both 0 and 1.
    S_top = bytes([11]) * 32
    o = sphincs.shake256(sphincs.TAG + bytes(N - 12) + bytes([sphincs.AUTOMATED]) + sphincs.adrs(0, 0, sphincs.KEYS) + S_top, N + 32)
    P_top, prf_top = o[:N], o[N:]
    surrogates_top = sphincs.secrets(P_top, S_top, LAYERS[2], sphincs.adrs(2, 0, sphincs.SURROGATE))
    mod, mask = 2**(8 * N), (1 << LAYERS[2]) - 1
    md = (K * A + 7) // 8
    tb = (sum(LAYERS[1:]) + 7) // 8
    for target in (0xfffff, 0xaa555, 0x55aaa, 0x80000):
        m_top = message(b"top", target.to_bytes(4, "big"))
        root_top = sphincs.climb(sphincs.wots_pk(P_top, S_top, 2, 0, target), target, surrogates_top, sphincs.tree_node(P_top, 2, 0))
        pk_top = P_top + root_top
        suffix = P_top + root_top + sphincs.FRAME + m_top
        R0 = int.from_bytes(H(prf_top + P_top + sphincs.FRAME + m_top)[:N], "big")
        i = 0
        while True:
            R = ((R0 + i) % mod).to_bytes(N, "big")
            if ((int.from_bytes(H(R + suffix)[md:md + tb], "big") >> LAYERS[1]) & mask) == target:
                break
            i += 1
        index, indices = sphincs.digest(R, P_top, root_top, m_top)
        assert sphincs.position(index, 2) == (0, target)
        M, fors = sphincs.fors_sign(P_top, S_top, *sphincs.position(index, 0), indices)
        sig_top = R + fors
        for layer in range(3):
            tree, leaf = sphincs.position(index, layer)
            wots = sphincs.wots_sign(P_top, S_top, layer, tree, leaf, M)
            if wots is None:
                raise RuntimeError("reference signing failed while generating a test vector")
            sig_top += wots
            if layer < 2:
                levels = sphincs.merkle([sphincs.wots_pk(P_top, S_top, layer, tree, j) for j in range(2**LAYERS[layer])],
                                        sphincs.tree_node(P_top, layer, tree))
                path, M = [levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])], levels[-1][0]
            else:
                path = surrogates_top
            sig_top += b"".join(path)
        before = calls
        assert sphincs.verify(pk_top, m_top, sig_top) and calls - before == scheme.VERIFY_CALLS
        vectors.append(("python_top_leaf_%05x" % target, pk_top, m_top, sig_top))

    return verifier_source(), test_source(vectors, rejected)


GAS_SAMPLE = 1000       # signatures the gas is measured on
SAMPLE_TEST = """// SPDX-License-Identifier: MIT OR Apache-2.0
// Written and removed by evm/gen.py --measure: the gas of the verifier on the calls of cache/gas_sample.bin.
pragma solidity 0.8.39;

import {LeanSphincs} from "../src/LeanSphincs.sol";

interface Vm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
}

contract GasSampleTest {
    event log_named_uint(string key, uint256 val);

    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    LeanSphincs v = new LeanSphincs();

RUN
    function test_sample() public {
        bytes memory all = vm.readFileBinary("cache/gas_sample.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 off = 0; off < all.length; off += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), off), SIZE)
            }
            (bool ok,) = run(cd);                      // warms the account
            require(ok, "a valid signature is rejected");
            uint256 used;
            (ok, used) = run(cd);
            require(ok);
            emit log_named_uint("sample: execution gas (call, warm)", used);
        }
    }

    function test_invalid() public {
        bytes memory all = vm.readFileBinary("cache/gas_invalid.bin");
        bytes memory cd = new bytes(SIZE);
        for (uint256 off = 0; off < all.length; off += SIZE) {
            assembly {
                mcopy(add(cd, 32), add(add(all, 32), off), SIZE)
            }
            run(cd);                                   // warms the account
            (bool ok, uint256 used) = run(cd);
            require(!ok, "a signature whose digits do not sum to the target is accepted");
            emit log_named_uint("invalid: execution gas (call, warm)", used);
        }
    }
}
"""


def signature_digit_counts(pk, m, sig):
    """Counts of each WOTS+C digit 0..W-1 across all layers of a valid signature."""
    P, root = pk[:N], pk[N:]
    at = N + K * (A + 1) * N
    index, indices = sphincs.digest(sig[:N], P, root, m)
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    counts = [0] * W
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        wots = sig[at:at + 4 + V * N]
        xs = sphincs.digits(P, layer, tree, leaf, M, wots[:4])
        assert len(xs) == V and sum(xs) == T
        for d in xs:
            counts[d] += 1
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        assert M is not None
        at += 4 + V * N
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root
    return tuple(counts)


def fit_gas_bound(counts_list, gas_list):
    """Fit exact integer `base + sum(cost[d] * counts[d])` (with cost[0] = cost[1] = 0) across all samples,
    verify zero residual on every sample, and return `(upper_bound, base, cost)` by maximizing over all
    length-V digit vectors in {0..W-1} summing to T."""
    nvars = 1 + (W - 2)     # base, cost[2], ..., cost[W-1]
    # Build a full-rank linear system by incremental Gaussian elimination over exact rationals.
    basis = []
    pivots = []
    for counts, g in zip(counts_list, gas_list):
        row = [Fraction(1)] + [Fraction(counts[d]) for d in range(2, W)] + [Fraction(g)]
        for brow, pcol in zip(basis, pivots):
            if row[pcol] != 0:
                f = row[pcol]
                row = [a - f * b for a, b in zip(row, brow)]
        pcol = next((j for j in range(nvars) if row[j] != 0), None)
        if pcol is not None:
            inv = Fraction(1, 1) / row[pcol]
            basis.append([a * inv for a in row])
            pivots.append(pcol)
            if len(basis) == nvars:
                break
    assert len(basis) == nvars, f"sample did not span all {nvars} digit cost parameters (rank {len(basis)})"
    # Back-substitute to solve for every unknown.
    sol = [None] * nvars
    for brow, pcol in reversed(list(zip(basis, pivots))):
        val = brow[nvars] - sum(brow[j] * sol[j] for j in range(nvars) if j != pcol and brow[j] != 0)
        assert val.denominator == 1, f"non-integer gas coefficient {val} at column {pcol}"
        sol[pcol] = val.numerator
    base = sol[0]
    cost = [0, 0] + sol[1:]
    # Verify exact zero-residual fit on every measured signature.
    for counts, g in zip(counts_list, gas_list):
        pred = base + sum(cost[d] * counts[d] for d in range(W))
        assert pred == g, f"gas model mismatch: predicted {pred}, measured {g}, counts={counts}"
    # Maximize per-layer digit cost over all digit vectors of length V summing to T.
    neg_inf = -10**18
    dp = [neg_inf] * (T + 1)
    dp[0] = 0
    for _ in range(V):
        ndp = [neg_inf] * (T + 1)
        for s in range(T + 1):
            cur = dp[s]
            if cur > neg_inf:
                for d in range(W):
                    if s + d <= T and cur + cost[d] > ndp[s + d]:
                        ndp[s + d] = cur + cost[d]
        dp = ndp
    upper_bound = base + len(LAYERS) * dp[T]
    assert upper_bound >= max(gas_list), (upper_bound, max(gas_list))
    return upper_bound, base, cost


def call(pk, m, sig):
    """The call verify(P, root, m0, m1, sig), ABI-encoded."""
    word = lambda x: x.ljust(32, bytes(1))
    return (H(b"verify(bytes32,bytes32,bytes32,bytes32,bytes)")[:4] + word(pk[:N]) + word(pk[N:]) + word(m[:32]) + word(m[32:])
            + (5 * 32).to_bytes(32, "big") + len(sig).to_bytes(32, "big") + sig.ljust(-(-len(sig) // 32) * 32, bytes(1)))


def sample_calls(job):
    """The calls verify(P, root, m0, m1, sig) of `count` signatures of the key of seed `seed`, ABI-encoded,
    together with each signature's WOTS+C digit histogram."""
    seed, first, count = job
    pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
    out, hists = b"", []
    for j in range(first, first + count):
        m = message(b"gas", j.to_bytes(4, "big"))
        sig = sign_vector(sk, m)
        hists.append(signature_digit_counts(pk, m, sig))
        out += call(pk, m, sig)
    return out, hists


INVALID_COUNTERS = 2**16    # the counters searched for the least digit sum


def invalid_calls(seed):
    """For each layer, the call of a valid signature whose one-time signature on that layer is given, in place of
    its counter, the one of the first INVALID_COUNTERS whose digits sum least: the layers below pass, and that
    layer's sum, below T, leaves its chains 600 - sum steps (a codeword's run 225). The verifier rejects each."""
    pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
    P, root = pk[:N], pk[N:]
    m = message(b"invalid", bytes(1))
    sig = sign_vector(sk, m)
    index, indices = sphincs.digest(sig[:N], P, root, m)
    at = N + K * (A + 1) * N
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:at])
    out = b""
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        total = lambda c: sum(sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c)))
        c = min(range(INVALID_COUNTERS), key=total)
        assert total(c) < T
        bad = sig[:at] + sphincs.be32(c) + sig[at + 4:]
        assert not sphincs.verify(pk, m, bad)
        out += call(pk, m, bad)
        wots = sig[at:at + 4 + V * N]
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, wots)
        at += len(wots)
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at:at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    assert M == root
    return out


def measure_sample(forge, calldata):
    """The gas of the verifier on GAS_SAMPLE signatures of 8 keys and on the calls of `invalid_calls`: (least, mean,
    largest, upper_bound, base, cost, the gas of each invalid call)."""
    import multiprocessing
    per = GAS_SAMPLE // 8
    with multiprocessing.Pool() as pool:
        invalid = pool.apply_async(invalid_calls, (bytes([40]) * 32,))
        parts = pool.map(sample_calls, [(bytes([32 + k]) * 32, k * per, per) for k in range(8)])
        invalid = invalid.get()
    sample = b"".join(p[0] for p in parts)
    hists = [h for p in parts for h in p[1]]
    assert len(sample) == GAS_SAMPLE * calldata and len(hists) == GAS_SAMPLE and len(invalid) == len(LAYERS) * calldata
    os.makedirs(os.path.join(HERE, "cache"), exist_ok=True)
    data, bad, test = (os.path.join(HERE, "cache", "gas_sample.bin"), os.path.join(HERE, "cache", "gas_invalid.bin"),
                       os.path.join(HERE, "test", "GasSample.t.sol"))
    try:
        open(data, "wb").write(sample)
        open(bad, "wb").write(invalid)
        open(test, "w").write(SAMPLE_TEST.replace("RUN", RUN).replace("SIZE", str(calldata)))
        run = subprocess.run([forge, "test", "-vv", "--match-path", "test/GasSample.t.sol"], cwd=HERE, capture_output=True, text=True)
    finally:
        for path in (data, bad, test):
            if os.path.exists(path):
                os.remove(path)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    gas = [int(x) for x in re.findall(r"sample: execution gas \(call, warm\): (\d+)", run.stdout)]
    rejected = [int(x) for x in re.findall(r"invalid: execution gas \(call, warm\): (\d+)", run.stdout)]
    assert len(gas) == GAS_SAMPLE and len(rejected) == len(LAYERS), (len(gas), len(rejected))
    upper_bound, base, cost = fit_gas_bound(hists, gas)
    return min(gas), round(sum(gas) / len(gas)), max(gas), upper_bound, base, cost, rejected


def file_sha256(*path):
    return hashlib.sha256(open(os.path.join(HERE, *path), "rb").read()).hexdigest()


def measure():
    """Runs the tests of the verifier and writes gas.json: the verifier's parameters, the exact worst-case
    warm-call gas upper bound fitted from GAS_SAMPLE signatures, and the sample statistics."""
    forge = os.environ.get("FORGE", "forge")
    version = subprocess.run([forge, "--version"], capture_output=True, text=True, check=True).stdout.split("\n")[0].split()[-1]
    run = subprocess.run([forge, "test", "-vv", "--match-path", "test/LeanSphincs.t.sol"], cwd=HERE, capture_output=True, text=True)
    assert run.returncode == 0, run.stdout[-3000:] + run.stderr[-3000:]
    solc = re.search(r'^solc *= *"(.*)"', open(os.path.join(HERE, "foundry.toml")).read(), re.M).group(1)
    log = {key: [int(x) for x in re.findall(r"\w+: %s: (\d+)" % re.escape(key), run.stdout)]
           for key in ("signature bytes", "calldata bytes", "calldata zero bytes", "execution gas (call, warm)")}
    gas = log["execution gas (call, warm)"]             # one per accepted vector
    assert len(gas) >= 3 and set(log["signature bytes"]) == {sphincs.SIG} and len(set(log["calldata bytes"])) == 1, log
    least, mean, largest, upper_bound, base, cost, rejected = measure_sample(forge, log["calldata bytes"][0])
    assert upper_bound >= max(gas + [largest]), (upper_bound, max(gas + [largest]))
    assert upper_bound >= max(rejected), f"calls whose digit sum on layer 0, 1 or 2 is not {T} take {rejected} gas, above the bound {upper_bound}"
    out = dict(forge=version, solc=solc, verifier="LeanSphincs", n=N, layers=LAYERS[::-1], fors=[K, A], wots=[V, W, T],
               signature_bytes=sphincs.SIG, calldata_bytes=log["calldata bytes"][0],
               hash_calls=scheme.VERIFY_CALLS, execution_gas=upper_bound,
               execution_gas_model=dict(base=base, digit_costs=cost),
               execution_gas_of_each_vector=gas,
               execution_gas_sample=dict(signatures=GAS_SAMPLE, least=least, mean=mean, largest=largest),
               execution_gas_of_invalid_digit_sums=dict(counters=INVALID_COUNTERS, of_each_layer=rejected),
               verifier_sha256=file_sha256("src", "LeanSphincs.sol"), test_sha256=file_sha256("test", "LeanSphincs.t.sol"),
               calldata_zero_bytes_of_each_vector=log["calldata zero bytes"])
    print(f"LeanSphincs: at most {out['execution_gas']} gas (warm call; vectors {' '.join(map(str, gas))}; {GAS_SAMPLE} signatures: {least} to {largest}, mean {mean}; digit sum not {T} on layer 0, 1, 2: {' '.join(map(str, rejected))}), {sphincs.SIG} bytes, {scheme.VERIFY_CALLS} hash calls")
    open(os.path.join(HERE, "gas.json"), "w").write(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    measure() if sys.argv[1:] == ["--measure"] else print(__doc__)
