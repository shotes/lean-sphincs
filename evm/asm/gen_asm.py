#!/usr/bin/env python3
"""A hand-scheduled EVM verifier of leanSPHINCS, emitted as runtime bytecode (no Solidity).

    python3 evm/asm/gen_asm.py            writes evm/asm/LeanSphincsAsm.bin (runtime) and prints its size

Same interface and answers as evm/src/LeanSphincs.sol: `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1,
bytes sig)`, false for a bad signature, a revert for calldata the ABI decoder refuses. What differs is the code:

- the canonical encoding (the offset word 0xa0, the length 6772, the calldata long enough) runs with every calldata
  offset a constant; any other encoding is decoded as Solidity decodes it and, if valid with length 6772, re-encoded
  canonically and verified by a STATICCALL of the contract to itself;
- a chain runs in one shared ladder of 15 steps of 16 bytes each, entered by a computed jump at the block of its
  digit (the byte of a lane word, 16 x + 4, is the jump target), instead of a tree of comparisons;
- a node of a Merkle path (FORS or hypertree) writes its height and index as one word at 0x22 (the tail of the
  word lands on the payload, which is written next), the value at its side read from a lane word of the index bits,
  and the sibling copied to the other side from a second lane word;
- every loop is unrolled and every function inlined but the ladder.

The memory layout is gen.py's: P at 0x00, the address at 0x14 (a word at 0x0a), the payload at 0x2a; the FORS
roots, then the one-time keys' chain ends, at 0x8a (P at 0x60, the address word at 0x6a)."""

import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, ".."), os.path.join(HERE, "..", "..", "scripts")]

from asm import Asm  # noqa: E402
import sphincs  # noqa: E402

# The parameters are evm/sphincs.py's.
N, LAYERS, K, A, V, W, T, MSG_LEN = (sphincs.N, sphincs.LAYERS, sphincs.K, sphincs.A, sphincs.V, sphincs.W, sphincs.T,
                                     sphincs.MSG_LEN)
SIG_LEN = sphincs.SIG
CHAIN, WOTS_PK, TREE, FORS_TREE, FORS_ROOTS, ENCODING = (sphincs.CHAIN, sphincs.WOTS_PK, sphincs.TREE, sphincs.FORS_TREE,
                                                         sphincs.FORS_ROOTS, sphincs.ENCODING)
FRAME = sphincs.FRAME
SELECTOR = int.from_bytes(sphincs.keccak256(b"verify(bytes32,bytes32,bytes32,bytes32,bytes)")[:4], "big")
# What the code below takes for granted: the digest's layout (gen.py's: 22 bytes of FORS indices, the bottom tree in
# bytes 22 to 25, its leaf in byte 26), a top tree of index 0, paths of at most 2 lane words (20 levels), chains
# and steps of a byte, a FORS index of at most 15 bits, digits of 4 bits whose 40 targets fit in a byte.
assert (N, K, A, V, W, MSG_LEN) == (20, 17, 10, 40, 16, 40) and len(LAYERS) == 3 and sum(LAYERS) == 30
assert (K * A + 7) // 8 == 22 and LAYERS[0] == 5 and sum(LAYERS[1:]) == 25 and max(LAYERS) <= 20
assert SIG_LEN == 6772 and CHAIN == 0 and SELECTOR == 0xF2FD7E98

SIG = 0xC4                      # the signature in canonical calldata: selector, 4 words, offset, length
CANONICAL_SIZE = SIG + SIG_LEN  # the least calldata the ABI decoder takes with the offset 0xa0 and this length
LADDER = 4                      # the pc of the ladder's first block: PUSH2 main, JUMP before it
BLOCK = 16                      # bytes of a block of the ladder

AW, PL = 0x0A, 0x2A             # the word of an address, the payload
HW = 0x22                       # the word of a node's height and index (the address's last 8 bytes)
STEP, NODE = PL + N, PL + 2 * N  # 0x3e, 0x52: the bytes hashed by a chain step or a FORS leaf, by a node
BUF = 0x60                      # P | ADRS | roots or chain ends
ENDS = BUF + PL                 # 0x8a
LANES = 0x100                   # two words, inside the chain ends: the jump targets, before the chains run


def lanes16(values):
    """A word whose 16-bit lane j (bits 16 j to 16 j + 15) is values[j]."""
    return sum(v << (16 * j) for j, v in enumerate(values))


def lane_byte(j):
    """The BYTE index of the low byte of lane j."""
    return 31 - 2 * j


def gen():
    a = Asm()
    a.push_label("main")
    a.op("JUMP")
    a.stack = []

    # ---------------------------------------------------------------- the ladder: block x runs steps x..14
    a.at(LADDER)
    a.mark("ladder steps")
    for j in range(W - 1):
        a.at(LADDER + BLOCK * j)
        a.label("step%d" % j, stack=["loc", "v"])
        a.push(j, size=4)                      # the step's byte (PUSH4: the block is 16 bytes)
        a.push(PL - 1)
        a.op("MSTORE8")
        a.push(PL)
        a.op("MSTORE")
        a.push(STEP)
        a.push(0)
        a.op("KECCAK256", "v")
    a.at(LADDER + BLOCK * (W - 1))
    a.mark("ladder exit")
    a.label("step%d" % (W - 1), stack=["t'", "cd'", "cb'", "loc", "v"])
    a.swap(1)
    a.op("MSTORE")                              # the chain's end at its place
    a.push(PL - 5)
    a.op("MSTORE8")                             # the next chain's byte, at 0x25
    a.op("CALLDATALOAD", "v")                   # the next chain's value
    a.swap(1)
    a.op("JUMP")                                # into the ladder at the next chain's digit
    assert LADDER + BLOCK * (W - 1) < 256

    # ---------------------------------------------------------------- the fast path's test
    a.label("main", stack=[])
    a.mark("dispatch")
    a.push(0x84)
    a.op("CALLDATALOAD")
    a.push(0xA0)
    a.op("XOR", "x")
    a.push(0xA4)
    a.op("CALLDATALOAD")
    a.push(SIG_LEN)
    a.op("XOR")
    a.op("OR", "x")
    a.op("CALLVALUE")
    a.op("OR", "x")
    a.push(SELECTOR)
    a.push(0)
    a.op("CALLDATALOAD")
    a.push(0xE0)
    a.op("SHR")
    a.op("XOR")
    a.op("OR", "x")
    a.push(CANONICAL_SIZE)
    a.op("CALLDATASIZE")
    a.op("LT")
    a.op("OR", "x")
    a.push_label("slow")
    a.op("JUMPI")
    assert a.stack == []

    # ---------------------------------------------------------------- the digest
    a.mark("digest and setup")
    a.push(SIG)
    a.op("CALLDATALOAD")
    a.push(0)
    a.op("MSTORE")                              # R (and 12 bytes after it) at 0
    a.push(0x04)
    a.op("CALLDATALOAD", "P")
    a.dup("P")
    a.push(N)
    a.op("MSTORE")                              # P at 0x14
    a.push(0x24)
    a.op("CALLDATALOAD")
    a.push(2 * N)
    a.op("MSTORE")                              # the root at 0x28
    a.push(int.from_bytes(FRAME.ljust(32, b"\0"), "big"), size=32)
    a.push(3 * N)
    a.op("MSTORE")                              # 0x00 18 context at 0x3c
    a.push(MSG_LEN)
    a.push(0x44)
    a.push(3 * N + len(FRAME))
    a.op("CALLDATACOPY")                        # m: m0 and the first 8 bytes of m1, contiguous in the calldata
    a.push(3 * N + len(FRAME) + MSG_LEN)
    a.push(0)
    a.op("KECCAK256", "d0")
    a.dup("P")
    a.push(0)
    a.op("MSTORE")                              # P at 0
    a.dup("P")
    a.push(BUF)
    a.op("MSTORE")                              # P at 0x60
    a.swap(1)                                   # [d0, P]
    a.push(96)
    a.op("SHR")
    a.push(176)
    a.op("SHL", "tail")                         # the bytes 10 to 19 of P, above every address

    # tree and leaf of the bottom layer
    a.push(0x1FFFFFF)
    a.dup("d0")
    a.push(48)
    a.op("SHR")
    a.op("AND", "tree")
    a.push(0x1F)
    a.dup("d0")
    a.push(40)
    a.op("SHR")
    a.op("AND", "leaf")
    a.dup("tree")
    a.push(104)
    a.op("SHL")
    a.dup("tail")
    a.op("OR", "lay")
    a.dup("leaf")
    a.push(64)
    a.op("SHL")
    a.dup("lay")
    a.op("OR", "W")                             # layer 0, the tree, the key pair: the one-time key's base
    # FORS: its base at 0x0a, the roots' address at 0x6a
    a.push(FORS_TREE << 96)
    a.dup("W")
    a.op("OR")
    a.push(AW)
    a.op("MSTORE")
    a.push(FORS_ROOTS << 96)
    a.dup("W")
    a.op("OR")
    a.push(BUF + AW)
    a.op("MSTORE")

    # ---------------------------------------------------------------- a path: levels 1..height
    REP = sum(1 << (15 * j) for j in range(10))         # s * REP: bit j of s at bit 16 j, no carries (s < 2^15)
    ONES = lanes16([1] * 10)
    SIDES = lanes16([PL << 8 | STEP] * 10)

    def lane_words(s, tag):
        """From the index bits `s` (on top, consumed; lanes from its 10 low bits): `L<tag>`, whose 16-bit lane j
        holds, for bit j, where the value goes (high byte: 0x2a for 0, 0x3e for 1) and where the sibling goes (low
        byte: 0x3e for 0, 0x2a for 1)."""
        a.push(REP)
        a.op("MUL")
        a.push(ONES)
        a.op("AND")
        a.push(N << 8 | N)
        a.op("MUL")
        a.push(SIDES)
        a.op("XOR", "L" + tag)

    def level(z, cd, tag, j, section):
        """Hash the node at height z: the value `h` (on top) and its sibling at calldata `cd`. `U` is the index
        << 192; `L<tag>` holds the bit of this level in lane j."""
        assert a.stack[-1] == "h"
        a.mark(section + " level address")
        a.dup("U")
        a.push(z)
        a.op("SHR")
        a.push(z << 224)
        a.op("OR")
        a.push(HW)
        a.op("MSTORE")                          # height and index; the tail of the word falls on the payload
        a.mark(section + " level value")
        a.dup("L" + tag)
        a.push(lane_byte(j) - 1)
        a.op("BYTE")
        a.op("MSTORE")                          # the value (32 bytes: on the left its tail is overwritten next)
        a.mark(section + " level sibling")
        a.push(N)
        a.push(cd)
        a.dup("L" + tag)
        a.push(lane_byte(j))
        a.op("BYTE")
        a.op("CALLDATACOPY")                    # the sibling, 20 bytes exactly
        a.mark(section + " level hash")
        a.push(NODE)
        a.push(0)
        a.op("KECCAK256", "h")

    # ---------------------------------------------------------------- FORS
    for c in range(K):
        a.mark("fors tree setup")
        # U = t << 192, t = c << 10 | s, s the bits 10 c to 10 c + 9 of the digest: one shift, one mask
        a.push(((1 << A) - 1) << 192)
        a.dup("d0")
        shift = 256 - A * (c + 1) - 192
        a.push(abs(shift))
        a.op("SHR" if shift > 0 else "SHL")
        a.op("AND")
        if c:
            a.push(c << (A + 192))
            a.op("OR")
        a.rename("U")
        a.dup("U")
        a.push(192)
        a.op("SHR")                             # t: 15 bits, its lane words those of its 10 low bits
        lane_words(None, "")
        a.dup("U")
        a.push(HW)
        a.op("MSTORE")                          # height 0, index t
        cd = SIG + N + (A + 1) * N * c
        a.push(cd)
        a.op("CALLDATALOAD")
        a.push(PL)
        a.op("MSTORE")                          # the secret
        a.mark("fors leaf hash")
        a.push(STEP)
        a.push(0)
        a.op("KECCAK256", "h")
        a.mark("fors levels")
        for z in range(1, A + 1):
            level(z, cd + N * z, "", z - 1, "fors")
        a.mark("fors tree end")
        a.push(ENDS + N * c)
        a.op("MSTORE")
        a.drop("L")
        a.drop("U")
    a.mark("fors roots hash")
    a.push(PL + N * K)
    a.push(BUF)
    a.op("KECCAK256", "M")

    # ---------------------------------------------------------------- the layers
    M16 = lanes16([0xFF] * 10)
    MH = int.from_bytes(b"\xf0" * 20 + bytes(12), "big")
    B4 = int.from_bytes(bytes([LADDER]) * 20 + bytes(12), "big")

    def model(digits):
        """The emitted code's digit sum and jump targets, over 256-bit words."""
        word = (1 << 256) - 1
        hi, lo = digits & MH, ((digits << 4) & word) & MH
        z = (hi >> 100) + (lo >> 100)
        total = ((z + (z >> 8)) & M16) % 0xFFFF
        his, los = (hi | B4).to_bytes(32, "big"), (lo | B4).to_bytes(32, "big")
        return total, [(his if i % 2 == 0 else los)[i // 2] for i in range(V)]

    sys.path.insert(0, os.path.join(HERE, ".."))
    import gen as reference                     # gen.py's edge patterns of a code, the ones its test uses
    for x in reference.digit_patterns():
        digits = [(x >> (252 - 4 * i)) & 15 for i in range(V)]
        assert model(x) == (sum(digits), [16 * d + LADDER for d in digits]), hex(x)
    at = N + K * (A + 1) * N
    for layer, height in enumerate(LAYERS):
        # stack: d0, tail, tree, leaf, lay, W (any order), M on top
        # the encoding: P | ADRS(ENCODING) | M | counter
        a.mark("wots encoding")
        a.push(ENCODING << 96)
        a.dup("W")
        a.op("OR")
        a.push(AW)
        a.op("MSTORE")
        a.push(PL)
        a.op("MSTORE")                          # M
        a.push(SIG + at)
        a.op("CALLDATALOAD")
        a.push(STEP)
        a.op("MSTORE")                          # the counter (4 bytes count)
        a.mark("wots encoding hash")
        a.push(STEP + 4)
        a.push(0)
        a.op("KECCAK256", "digits")
        a.mark("wots digits and sum")
        a.push(WOTS_PK << 96)
        a.dup("W")
        a.op("OR")
        a.push(BUF + AW)
        a.op("MSTORE")                          # the leaf's address, for its hash
        a.dup("W")
        a.push(AW)
        a.op("MSTORE")                          # CHAIN, chain 0, step 0
        # the digits in lanes of a byte, 16 x each: HI the high digit of each byte, LO the low one
        a.push(MH)
        a.dup("digits")
        a.op("AND", "HI")
        a.swap(1)
        a.push(4)
        a.op("SHL")
        a.push(MH)
        a.op("AND", "LO")
        # the sum: the 20 bytes of HI / 16 + LO / 16 (each at most 30), pairs folded into 16-bit lanes (at most
        # 60), and the sum of the lanes is the word mod 2^16 - 1 (at most 600)
        a.push(0xFFFF)
        a.dup("HI")
        a.push(100)
        a.op("SHR")
        a.dup("LO")
        a.push(100)
        a.op("SHR")
        a.op("ADD", "z")                        # (HI + LO would carry out of the word at the top byte)
        a.dup("z")
        a.push(8)
        a.op("SHR")
        a.op("ADD")
        a.push(M16)
        a.op("AND")
        a.op("MOD")
        a.push(T)
        a.op("XOR")
        a.push_label("refuse")
        a.op("JUMPI")
        # the jump targets: 16 x + LADDER in each byte, kept at LANES while the parameters are pushed (the chain
        # ends overwrite them later)
        a.push(B4)
        a.op("OR")
        a.push(LANES + 32)
        a.op("MSTORE")                          # LO
        a.push(B4)
        a.op("OR")
        a.push(LANES)
        a.op("MSTORE")                          # HI
        # the parameters of chains 39 to 1, each under the chain before: its target, its value's offset, its
        # byte, and the place of the end of the chain before it; at the bottom, where the last chain goes on
        a.mark("wots chain prologue")
        cont = "chains_%d" % layer
        a.push_label(cont, "t'")
        a.push(0, "cd'")
        a.push(0, "cb'")
        for i in range(V - 1, -1, -1):
            a.push(ENDS + N * i, "loc")
            if i:
                a.push(LANES + 32 * (i % 2))
                a.op("MLOAD")
                a.push(i // 2)
                a.op("BYTE", "t'")
                a.push(SIG + at + 4 + N * i, "cd'")
                a.push(i, "cb'")
        a.push(SIG + at + 4)
        a.op("CALLDATALOAD", "v")
        a.push(LANES)
        a.op("MLOAD")
        a.push(0)
        a.op("BYTE")
        a.op("JUMP")
        a.mark("path setup")
        a.label(cont, stack=a.stack[:-(4 * V - 1) - 2] + ["junk"])
        a.drop("junk")
        # the path: TREE, key pair 0, at 0x0a (the leaf's hash reads 0x60 on); height and index per node at 0x22
        a.push(TREE << 96)
        a.dup("lay")
        a.op("OR")
        a.push(AW)
        a.op("MSTORE")
        tags = []
        for half in range((height + 9) // 10):
            a.dup("leaf")
            if half:
                a.push(10 * half)
                a.op("SHR")
            if height > 10 * (half + 1):
                a.push(0x3FF)
                a.op("AND")
            tag = "p%d" % half
            lane_words(None, tag)
            tags.append(tag)
        a.dup("leaf")
        a.push(192)
        a.op("SHL", "U")
        a.mark("wots leaf hash")
        a.push(PL + N * V)
        a.push(BUF)
        a.op("KECCAK256", "h")                  # the one-time key's leaf
        at += 4 + N * V
        for z in range(1, height + 1):
            level(z, SIG + at + N * (z - 1), tags[(z - 1) // 10], (z - 1) % 10, "path")
        a.mark("layer transition")
        for name in ["U"] + ["L" + tag for tag in tags]:
            a.discard(name)
        at += N * height
        # the next layer: its tree and leaf from this tree
        a.rename("M")
        if layer + 1 < len(LAYERS):
            nxt = LAYERS[layer + 1]
            for name in ("leaf", "W", "lay"):
                a.discard(name)
            # the leaf of the next layer is the low bits of this tree, its tree the rest
            a.push((1 << nxt) - 1)
            a.dup("tree")
            a.op("AND", "leaf")
            a.bring("tree")
            a.push(nxt)
            a.op("SHR", "tree")
            a.push((layer + 1) << 168)
            a.dup("tail")
            a.op("OR")
            if layer + 1 < len(LAYERS) - 1:     # the top tree is 0
                a.dup("tree")
                a.push(104)
                a.op("SHL")
                a.op("OR")
            a.rename("lay")
            a.dup("leaf")
            a.push(64)
            a.op("SHL")
            a.dup("lay")
            a.op("OR", "W")
            a.bring("M")
    assert at == SIG_LEN

    # ---------------------------------------------------------------- the answer
    a.mark("answer")
    a.push(((1 << (8 * N)) - 1) << (256 - 8 * N))
    a.op("AND")
    a.push(0x24)
    a.op("CALLDATALOAD")
    a.op("EQ", "ok")
    a.push(0x64)
    a.op("CALLDATALOAD")
    a.push(8 * (MSG_LEN - 32))
    a.op("SHL")
    a.push(0x04)
    a.op("CALLDATALOAD")
    a.push(8 * N)
    a.op("SHL")
    a.op("OR")
    a.op("ISZERO")
    a.op("AND")
    a.push(0)
    a.op("MSTORE")
    a.push(32)
    a.push(0)
    a.op("RETURN")

    # ---------------------------------------------------------------- false
    a.mark("refuse")
    a.label("refuse", stack=[])
    a.push(0)
    a.push(0)
    a.op("MSTORE")
    a.push(32)
    a.push(0)
    a.op("RETURN")

    # ---------------------------------------------------------------- any other encoding: Solidity's decoder
    a.mark("slow path")
    a.label("slow", stack=[])
    a.push(3)
    a.op("CALLDATASIZE")
    a.op("GT")
    a.op("ISZERO")
    a.push(SELECTOR)
    a.push(0)
    a.op("CALLDATALOAD")
    a.push(0xE0)
    a.op("SHR")
    a.op("XOR")
    a.op("OR")
    a.op("CALLVALUE")
    a.op("OR")
    a.push(0xA0)
    a.push(4)
    a.op("CALLDATASIZE")
    a.op("SUB")
    a.op("SLT")                                 # calldatasize - 4 < 0xa0, signed
    a.op("OR")
    a.push_label("revert")
    a.op("JUMPI")
    a.push(0x84)
    a.op("CALLDATALOAD", "off")
    a.push((1 << 64) - 1)
    a.dup("off")
    a.op("GT")
    a.op("CALLDATASIZE")
    a.push(0x23)
    a.dup("off")
    a.op("ADD")
    a.op("SLT")
    a.op("ISZERO")
    a.op("OR")
    a.push_label("revert")
    a.op("JUMPI")
    a.push(4)
    a.dup("off")
    a.op("ADD")
    a.op("CALLDATALOAD", "len")
    a.push((1 << 64) - 1)
    a.dup("len")
    a.op("GT")
    a.op("CALLDATASIZE")
    a.dup("len")
    a.push(0x24)
    a.dup("off")
    a.op("ADD")
    a.op("ADD")
    a.op("GT")
    a.op("OR")
    a.push_label("revert")
    a.op("JUMPI")
    a.push(SIG_LEN)
    a.op("XOR")
    a.push_label("refuse")
    a.op("JUMPI")                               # another length: false
    # canonical: the selector and the four words, the offset 0xa0, the length, the signature
    a.push(0x84)
    a.push(0)
    a.push(0)
    a.op("CALLDATACOPY")
    a.push(0xA0)
    a.push(0x84)
    a.op("MSTORE")
    a.push(SIG_LEN)
    a.push(0xA4)
    a.op("MSTORE")
    a.push(SIG_LEN)
    a.push(0x24)
    a.dup("off")
    a.op("ADD")
    a.push(SIG)
    a.op("CALLDATACOPY")
    a.drop("off")
    a.push(32)
    a.push(0)
    a.push(CANONICAL_SIZE)
    a.push(0)
    a.op("ADDRESS")
    a.op("GAS")
    a.op("STATICCALL", "success")
    a.push_label("returned")
    a.op("JUMPI")
    a.label("revert", stack=[])
    a.push(0)
    a.push(0)
    a.op("REVERT")
    a.label("returned", stack=[])
    a.push(32)
    a.push(0)
    a.op("RETURN")
    return a


if __name__ == "__main__":
    a = gen()
    code = a.code()
    out = os.path.join(HERE, "LeanSphincsAsm.bin")
    open(out, "wb").write(code)
    json.dump(a.marks, open(os.path.join(HERE, "LeanSphincsAsm.marks.json"), "w"))
    # the initcode: copy the runtime after it to memory 0 and return it
    # PUSH2 len, DUP1, PUSH1 10, PUSH0, CODECOPY (to 0, from 10, len bytes), PUSH0, RETURN (from 0, len bytes)
    head = bytes([0x61]) + len(code).to_bytes(2, "big") + bytes([0x80, 0x60, 10, 0x5F, 0x39, 0x5F, 0xF3])
    assert len(head) == 10
    open(os.path.join(HERE, "LeanSphincsAsm.init.bin"), "wb").write(head + code)
    print("runtime bytes", len(code), "->", out)
