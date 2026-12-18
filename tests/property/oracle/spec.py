"""evm/sphincs.py, function by function, on native hashes; and the numbers of scripts/scheme.py."""

#     be <width> <x>
#     adrs <layer> <tree> <type> <keypair> <word2> <word3>
#     th <P> <address> <x>
#     secrets <P> <S> <count> <address>
#     chunks <x> <size>
#     merkle <node> <leaves>                        The levels, leaves first.
#     climb <node> <value> <index> <path>
#     chain <P> <layer> <tree> <leaf> <i> <value> <start> <stop>
#     digits <P> <layer> <tree> <leaf> <M> <counter>
#     wotssecrets <P> <S> <layer> <tree> <leaf>
#     wotspk <P> <S> <layer> <tree> <leaf>
#     counter <P> <layer> <tree> <leaf> <M> <attempts> <c>
#     counterofsum <P> <layer> <tree> <leaf> <M> <total> <attempts>
#     wotscounter <P> <S> <layer> <tree> <leaf> <M> <attempts>
#                                                   The counter of `sphincs.wots_sign`, stopped at that number.
#     leastcounter <P> <layer> <tree> <leaf> <M> <c>
#                                                   `M` with its last four bytes counted up until the least counter
#                                                   whose digits sum to T is `c`.
#     wotssign <P> <S> <layer> <tree> <leaf> <M>
#     wotspkfromsig <P> <layer> <tree> <leaf> <M> <sig>
#     forssign <P> <S> <tree> <leaf> <indices>      `<key> <sig>`
#     forspkfromsig <P> <tree> <leaf> <indices> <sig>
#     digest <R> <P> <root> <m>                     `<index> <indices>`
#     position <index> <layer>                      `<tree> <leaf>`
#     keygen <S> <b>                                `<pk> <prf> <kept> <surrogates>`
#     keygenas <S> <b> <STANDARD|AUTOMATED>         The same, `keygen` run with that name of a profile set to `b`.
#     derive <S> <b>                                `<P> <prf>` of `sphincs.keygen` as it stands, or `refused`.
#     parameters                                    `<name>=<value>` for each constant of sphincs.py that the
#                                                   specification defines too; bytes in hexadecimal, a list by `,`.
#     profiles                                      `<heights> <heights> <limits>`, each of the standard profile
#                                                   and of the automated: sphincs.py, then scripts/scheme.py twice.
#     randomizer <P> <root> <b> <m> <attempts> <R>  `<R> <index> <indices>`
#     edge <P> <root> <m> <R> <in|out>              The first randomizer from `R` on whose top leaf is at an edge of
#                                                   the kept leaves: `2^b - 1` (`in`) or `2^b` (`out`), for some `b`.
#     start <S> <b> <m>                             The first randomizer that `sign` tries, as a number.
#     signlayer <S> <b> <index> <layer> <M>         `<sig> <root>`
#     sign <S> <b> <m>
#     resign <S> <b> <m> <sig> <layer> <total>      The signature, a layer signed again at that digit sum.
#     signlength <P> <prf> <root> <m>               `refused` or `signed`: `sphincs.sign` on a message of any length.
#                                                   It refuses with `None`.
#     signnumbered <P> <prf> <root> <b> <m>         A signature of a key whose top nodes are numbered.
#     signlayernumbered <P> <prf> <root> <b> <index> <M>
#                                                   The top layer of such a key at `index`, signing `M`.
#     signanylength <S> <b> <m>                     `<pk> <sig> <at its length> <as it stands>`: `sphincs.sign` with
#                                                   `MSG_LEN` the length of `m`, then `sphincs.verify` on it with
#                                                   that `MSG_LEN`, and as it stands, `true` or `false` each.
#     verify <pk> <m> <sig>
#     verifycalls <pk> <m> <sig>                    `<true|false> <calls>`: `sphincs.verify`, and its number of calls
#                                                   of Keccak-256.
#     model                                         The numbers of scripts/scheme.py, `name=value` each.
#     keygencost <b>                                `<permutations> <hash calls>` of scripts/scheme.py.
#     statebytes <b>                                `state_bytes` of scripts/scheme.py.
#     signedrandomizer <P> <prf> <root> <b> <m> [<first>]
#                                                   The randomizer of what `sphincs.sign` signs; with `first`, when
#                                                   its search starts at that number.
#     leanvectors                                   `<name>=<0 or 1>` each: a vector of formal/Tests/Spec.lean is
#                                                   what sphincs.py makes.
#
# Bytes are in hexadecimal, `-` for none.  A list is joined by `,`, and `.` is the empty list.
# A node is `tree:<P>:<layer>:<tree>` or `fors:<P>:<tree>:<leaf>:<c>`.
# An answer that the reference has none for is `none`.
#
# Where sphincs.py has no function of its own (the search of a counter from any start, one layer of the signer),
# the lines of `wots_sign` and `sign` are repeated here, as they stand there.  Its own searches, of `wots_sign`
# and of `randomizer`, stop at `sphincs.ATTEMPTS`, which they read at the call: `bounded` sets it for one.

import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import signer  # noqa: E402
from common import scheme, sphincs, tohex, unhex  # noqa: E402

N, K, A, V, W, T, LAYERS = sphincs.N, sphincs.K, sphincs.A, sphincs.V, sphincs.W, sphincs.T, sphincs.LAYERS


def numbers(values):
    return ",".join(str(value) for value in values) or "."


def unnumbers(word):
    return [] if word == "." else [int(value) for value in word.split(",")]


def strings(values):
    return ",".join(tohex(value) for value in values) or "."


def unstrings(word):
    return [] if word == "." else [unhex(value) for value in word.split(",")]


def node_of(word):
    kind, P, *rest = word.split(":")
    P, rest = unhex(P), [int(value) for value in rest]
    if kind == "tree":
        return sphincs.tree_node(P, *rest)
    return sphincs.fors_node(P, *rest)


def counter(P, layer, tree, leaf, M, attempts, c):
    """The least counter from `c` on whose digits sum to T, in `attempts` tries: the search of `wots_sign`."""
    for _ in range(attempts):
        if sum(sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))) == T:
            return c
        c += 1
    return None


def counter_of_sum(P, layer, tree, leaf, M, total, attempts):
    """The least counter whose digits sum to `total`, in `attempts` tries."""
    for c in range(attempts):
        if sum(sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))) == total:
            return c
    return None


def least_counter(P, layer, tree, leaf, M, c):
    """`M` with its last four bytes counted up from their own number, modulo 2^32, until the least counter whose
    digits sum to T is `c`.  The least counter of a value is 0 once in some seventeen hundred values."""
    head, k = M[:-4], int.from_bytes(M[-4:], "big")
    while True:
        value = head + (k % 2**32).to_bytes(4, "big")
        if counter(P, layer, tree, leaf, value, c + 1, 0) == c:
            return value
        k += 1


def edge(P, root, m, R, inside):
    """The first randomizer from `R` on, modulo 2^(8 N), whose top leaf is at an edge of the kept leaves of some key:
    the last that it keeps, 2^b - 1 for a b from 0 to the height of the top tree, or the first that it does not, 2^b
    for a b below that height.  A top leaf lands on one of these once in some fourteen thousand tries."""
    top = LAYERS[2]
    edges = {(1 << b) - 1 for b in range(top + 1)} if inside else {1 << b for b in range(top)}
    while True:
        index, _ = sphincs.digest(R.to_bytes(N, "big"), P, root, m)
        if sphincs.position(index, 2)[1] in edges:
            return R
        R = (R + 1) % 2 ** (8 * N)


ADDRESS_TYPES = ["CHAIN", "WOTS_PK", "TREE", "FORS_TREE", "FORS_ROOTS", "WOTS_PRF", "FORS_PRF", "ENCODING", "SURROGATE",
                 "KEYS"]  # fmt: skip


def parameters():
    """The constants of sphincs.py that Scheme/Spec.lean defines too, as they stand at the call."""
    sizes = ["N", "K", "A", "V", "W", "T", "MSG_LEN", "SIG", "ATTEMPTS"]
    profiles = [("LAYERS", numbers(sphincs.LAYERS)), ("STANDARD", sphincs.STANDARD), ("AUTOMATED", sphincs.AUTOMATED)]
    strings_ = [(name, tohex(getattr(sphincs, name))) for name in ["TAG", "CONTEXT", "FRAME"]]
    return ([(name, getattr(sphincs, name)) for name in sizes] + profiles + strings_
            + [(name, getattr(sphincs, name)) for name in ADDRESS_TYPES])


def bounded(attempts, search, *arguments):
    """A function of sphincs.py, its searches stopped at `attempts` tries."""
    saved = sphincs.ATTEMPTS
    sphincs.ATTEMPTS = attempts
    try:
        return search(*arguments)
    finally:
        sphincs.ATTEMPTS = saved


class AnyLevel:
    """A level of a kept subtree that nobody built: every index holds a node."""

    def __getitem__(self, index):
        return bytes(N)


class NumberedLevel:
    """A level of a kept subtree that nobody built: a node is its height in two bytes, then its index."""

    def __init__(self, height):
        self.height = height

    def __getitem__(self, index):
        return self.height.to_bytes(2, "big") + index.to_bytes(N - 2, "big")


def signed_randomizer(P, prf, root, b, m, first=None):
    """The randomizer of what `sphincs.sign` itself signs, for a key that keeps `2^b` top leaves.

    The search is inside `sign`, so the key is made by hand: its kept subtree is not built, which the
    search does not read.  With `first`, the hash that gives `sign` its first randomizer answers that number."""
    keccak256 = sphincs.keccak256

    def answered(data):
        if first is not None and data == prf + P + sphincs.FRAME + m:
            return first.to_bytes(N, "big") + bytes(32 - N)
        return keccak256(data)

    sphincs.keccak256 = answered
    try:
        return sphincs.sign((bytes(32), P, prf, root, b, [AnyLevel()] * b, []), m)[:N]
    finally:
        sphincs.keccak256 = keccak256


def numbered_key(P, prf, root, b):
    """A key by hand that keeps `2^b` top leaves: the node of its kept subtree at height `z` and index `i`
    is `z` in two bytes and `i` in `N - 2`, and a surrogate is `ffff` and its number."""
    surrogates = [b"\xff\xff" + j.to_bytes(N - 2, "big") for j in range(LAYERS[2] - b)]
    return bytes(32), P, prf, root, b, [NumberedLevel(z) for z in range(b)], surrogates


def sign_numbered(P, prf, root, b, m):
    """A signature of `sphincs.sign` for a key by hand that keeps `2^b` top leaves, with a top path to read."""
    return sphincs.sign(numbered_key(P, prf, root, b), m)


def sign_layer_numbered(P, prf, root, b, index, M):
    """The top layer of `sphincs.sign` at `index`, and the root it signs at the layer above."""
    sig, root2 = sign_layer(numbered_key(P, prf, root, b), int(index), 2, unhex(M))
    return tohex(sig) + "\t" + tohex(root2)


def sign_length(P, prf, root, m):
    """Whether `sphincs.sign` refuses a message, for a key by hand that keeps every top leaf."""
    sig = sphincs.sign((bytes(32), P, prf, root, LAYERS[2], [AnyLevel()] * LAYERS[2], []), m)
    return "refused" if sig is None else "signed"


def sign_any_length(S, b, m):
    """A signature of a message of any length, which `sphincs.sign` makes when `MSG_LEN` is the length of the message
    for the call, as a signer without the check would; and whether `sphincs.verify` takes it with that `MSG_LEN`,
    and as it stands."""
    pk, sk = key(S, b)
    saved = sphincs.MSG_LEN
    sphincs.MSG_LEN = len(m)
    try:
        sig = sphincs.sign(sk, m)
        at_its_length = sphincs.verify(pk, m, sig)
    finally:
        sphincs.MSG_LEN = saved
    as_it_stands = sphincs.verify(pk, m, sig)
    return "\t".join([tohex(pk), tohex(sig), str(at_its_length).lower(), str(as_it_stands).lower()])


class Derived(Exception):
    """Key generation reached its first one-time key."""


def derive(S, b):
    """`P` and `prf` of `sphincs.keygen` as it stands, which is stopped at its first one-time key; or `refused`.

    `key` below makes keys of any height around the checks of `keygen`; this runs them."""
    reads = []
    shake256, wots_pk = sphincs.shake256, sphincs.wots_pk

    def read(data, length):
        reads.append(shake256(data, length))
        return reads[-1]

    def stop(*arguments):
        raise Derived

    sphincs.shake256, sphincs.wots_pk = read, stop
    try:
        sphincs.keygen(S, b)
    except ValueError:
        return "refused"
    except Derived:
        pass
    finally:
        sphincs.shake256, sphincs.wots_pk = shake256, wots_pk
    return tohex(reads[0][:N]) + "\t" + tohex(reads[0][N:])


def sign_layer(sk, index, layer, M):
    """One turn of the loop of `sign`: the signature of a layer, and what the layer above signs."""
    S, P, prf, root, b, kept, surrogates = sk
    tree, leaf = sphincs.position(index, layer)
    sig = sphincs.wots_sign(P, S, layer, tree, leaf, M)
    if layer < 2:
        leaves = [sphincs.wots_pk(P, S, layer, tree, j) for j in range(2 ** LAYERS[layer])]
        levels = sphincs.merkle(leaves, sphincs.tree_node(P, layer, tree))
        path, M = [levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])], levels[-1][0]
    else:
        path, M = [kept[z][(leaf >> z) ^ 1] for z in range(b)] + surrogates, root
    return sig + b"".join(path), M


def key(S, b):
    return signer.key(f"{S.hex()}:{b}:-")


def key_as(S, b, profile):
    """`sphincs.keygen` at any `b`, its check passed as `signer.keygen` passes it, by giving the name of one profile,
    STANDARD or AUTOMATED, the value `b` for the call.  The body of `keygen` reads that name too: a body that reads a
    profile where it should read `b` gives the key of `b` under one of the two names and another key under the other."""
    saved = getattr(sphincs, profile)
    setattr(sphincs, profile, b)
    try:
        return sphincs.keygen(S, b)
    finally:
        setattr(sphincs, profile, saved)


def lean_vectors():
    """The standard key and signature of formal/Tests/Spec.lean, and the parts of them that it names, against
    what sphincs.py makes of the same seed and message."""
    text = open(os.path.join(common.ROOT, "formal", "Tests", "Spec.lean")).read()
    pattern = r"^def (\w+) : Bytes := hex \(?((?:\s*\"[0-9a-f]*\"\s*(?:\+\+)?)+)\)?"
    lean = {
        match.group(1): bytes.fromhex("".join(re.findall(r'"([0-9a-f]*)"', match.group(2))))
        for match in re.finditer(pattern, text, re.M)
    }
    seed, message = bytes(range(0x80, 0xA0)), bytes(range(0xA0, 0xA0 + sphincs.MSG_LEN))
    pk, sk = sphincs.keygen(seed, sphincs.STANDARD)
    _, P, prf, root, _, kept, _ = sk
    sig = sphincs.sign(sk, message)
    made = {"publicKey": pk, "signature": sig, "P": P, "prf": prf, "root": root, "keptRoot": kept[-1][0], "R": sig[:N]}
    return "\t".join(f"{name}={int(lean.get(name) == value)}" for name, value in made.items())


MODEL = [
    "N", "ADRS", "RATE", "STEP", "NODE", "DERIVE", "WOTS_DERIVE", "FORS_TREE_DERIVE", "WOTS_PK", "RND", "DIGEST",
    "KEYS", "ENCODING", "ROOTS", "LEAF", "FORS_SIGN", "FORS_VERIFY", "WOTS_VERIFY_STEPS", "LOWER_TREES", "SIZE",
    "VERIFY", "VERIFY_CALLS", "CALLDATA", "TARGET_SUM",
]  # fmt: skip


def answer(words):
    match words:
        case ["be", width, x]:
            return tohex(int(x).to_bytes(int(width), "big"))
        case ["adrs", *fields]:
            return tohex(sphincs.adrs(*[int(field) for field in fields]))
        case ["th", P, address, x]:
            return tohex(sphincs.th(unhex(P), unhex(address), unhex(x)))
        case ["secrets", P, S, count, address]:
            return strings(sphincs.secrets(unhex(P), unhex(S), int(count), unhex(address)))
        case ["chunks", x, size]:
            return strings(sphincs.chunks(unhex(x), int(size)))
        case ["merkle", node, leaves]:
            levels = sphincs.merkle(unstrings(leaves), node_of(node))
            return ";".join(strings(level) for level in levels)
        case ["climb", node, value, index, path]:
            return tohex(sphincs.climb(unhex(value), int(index), unstrings(path), node_of(node)))
        case ["chain", P, layer, tree, leaf, i, value, start, stop]:
            return tohex(
                sphincs.chain(unhex(P), int(layer), int(tree), int(leaf), int(i), unhex(value), int(start), int(stop))
            )
        case ["digits", P, layer, tree, leaf, M, c]:
            return numbers(sphincs.digits(unhex(P), int(layer), int(tree), int(leaf), unhex(M), unhex(c)))
        case ["wotssecrets", P, S, layer, tree, leaf]:
            return strings(sphincs.wots_secrets(unhex(P), unhex(S), int(layer), int(tree), int(leaf)))
        case ["wotspk", P, S, layer, tree, leaf]:
            return tohex(sphincs.wots_pk(unhex(P), unhex(S), int(layer), int(tree), int(leaf)))
        case ["counter", P, layer, tree, leaf, M, attempts, c]:
            found = counter(unhex(P), int(layer), int(tree), int(leaf), unhex(M), int(attempts), int(c))
            return "none" if found is None else str(found)
        case ["counterofsum", P, layer, tree, leaf, M, total, attempts]:
            found = counter_of_sum(unhex(P), int(layer), int(tree), int(leaf), unhex(M), int(total), int(attempts))
            return "none" if found is None else str(found)
        case ["wotscounter", P, S, layer, tree, leaf, M, attempts]:
            place = unhex(P), unhex(S), int(layer), int(tree), int(leaf), unhex(M)
            sig = bounded(int(attempts), sphincs.wots_sign, *place)
            return "none" if sig is None else str(int.from_bytes(sig[:4], "big"))
        case ["leastcounter", P, layer, tree, leaf, M, c]:
            return tohex(least_counter(unhex(P), int(layer), int(tree), int(leaf), unhex(M), int(c)))
        case ["wotssign", P, S, layer, tree, leaf, M]:
            return tohex(sphincs.wots_sign(unhex(P), unhex(S), int(layer), int(tree), int(leaf), unhex(M)))
        case ["wotspkfromsig", P, layer, tree, leaf, M, sig]:
            pk = sphincs.wots_pk_from_sig(unhex(P), int(layer), int(tree), int(leaf), unhex(M), unhex(sig))
            return "none" if pk is None else tohex(pk)
        case ["forssign", P, S, tree, leaf, indices]:
            pk, sig = sphincs.fors_sign(unhex(P), unhex(S), int(tree), int(leaf), unnumbers(indices))
            return tohex(pk) + "\t" + tohex(sig)
        case ["forspkfromsig", P, tree, leaf, indices, sig]:
            return tohex(
                sphincs.fors_pk_from_sig(unhex(P), int(tree), int(leaf), unnumbers(indices), unhex(sig))
            )
        case ["digest", R, P, root, m]:
            index, indices = sphincs.digest(unhex(R), unhex(P), unhex(root), unhex(m))
            return f"{index}\t{numbers(indices)}"
        case ["position", index, layer]:
            tree, leaf = sphincs.position(int(index), int(layer))
            return f"{tree}\t{leaf}"
        case ["keygen", S, b]:
            pk, (_, _, prf, _, _, kept, surrogates) = key(unhex(S), int(b))
            return "\t".join([tohex(pk), tohex(prf), ";".join(strings(level) for level in kept), strings(surrogates)])
        case ["keygenas", S, b, profile]:
            pk, (_, _, prf, _, _, kept, surrogates) = key_as(unhex(S), int(b), profile)
            return "\t".join([tohex(pk), tohex(prf), ";".join(strings(level) for level in kept), strings(surrogates)])
        case ["randomizer", P, root, b, m, attempts, R]:
            found = bounded(int(attempts), sphincs.randomizer, unhex(P), unhex(root), int(b), unhex(m), int(R))
            if found is None:
                return "none"
            return f"{tohex(found[0])}\t{found[1]}\t{numbers(found[2])}"
        case ["edge", P, root, m, R, side]:
            return str(edge(unhex(P), unhex(root), unhex(m), int(R), side == "in"))
        case ["signedrandomizer", P, prf, root, b, m, *first]:
            first = int(first[0]) if first else None
            return tohex(signed_randomizer(unhex(P), unhex(prf), unhex(root), int(b), unhex(m), first))
        case ["signnumbered", P, prf, root, b, m]:
            return tohex(sign_numbered(unhex(P), unhex(prf), unhex(root), int(b), unhex(m)))
        case ["signlayernumbered", P, prf, root, b, index, M]:
            return sign_layer_numbered(unhex(P), unhex(prf), unhex(root), int(b), int(index), M)
        case ["signanylength", S, b, m]:
            return sign_any_length(unhex(S), int(b), unhex(m))
        case ["signlength", P, prf, root, m]:
            return sign_length(unhex(P), unhex(prf), unhex(root), unhex(m))
        case ["derive", S, b]:
            return derive(unhex(S), int(b))
        case ["parameters"]:
            return "\t".join(f"{name}={value}" for name, value in parameters())
        case ["profiles"]:
            return "\t".join([
                f"{sphincs.STANDARD} {sphincs.AUTOMATED}",
                f"{scheme.STANDARD} {scheme.AUTOMATED}",
                f"{scheme.LIMITS[scheme.STANDARD]} {scheme.LIMITS[scheme.AUTOMATED]}",
            ])  # fmt: skip
        case ["start", S, b, m]:
            _, (_, P, prf, _, _, _, _) = key(unhex(S), int(b))
            return str(int.from_bytes(sphincs.keccak256(prf + P + sphincs.FRAME + unhex(m))[:N], "big"))
        case ["signlayer", S, b, index, layer, M]:
            _, sk = key(unhex(S), int(b))
            sig, root = sign_layer(sk, int(index), int(layer), unhex(M))
            return tohex(sig) + "\t" + tohex(root)
        case ["sign", S, b, m]:
            _, sk = key(unhex(S), int(b))
            return tohex(sphincs.sign(sk, unhex(m)))
        case ["resign", S, b, m, sig, layer, total]:
            name = f"{unhex(S).hex()}:{b}:-"
            return tohex(signer.resign(name, unhex(m), unhex(sig), int(layer), int(total), 0, False))
        case ["verify", pk, m, sig]:
            return "true" if sphincs.verify(unhex(pk), unhex(m), unhex(sig)) else "false"
        case ["verifytrace", pk, m, sig]:
            accepted, inputs = common.logged(
                lambda: sphincs.verify(unhex(pk), unhex(m), unhex(sig))
            )
            hashes = ",".join(value.hex() for value in inputs) or "-"
            return ("true" if accepted else "false") + "\t" + hashes
        case ["verifycalls", pk, m, sig]:
            ok, inputs = common.logged(lambda: sphincs.verify(unhex(pk), unhex(m), unhex(sig)))
            return ("true" if ok else "false") + "\t" + str(len(inputs))
        case ["model"]:
            return "\t".join(f"{name}={getattr(scheme, name)}" for name in MODEL)
        case ["leanvectors"]:
            return lean_vectors()
        case ["keygencost", b]:
            return f"{scheme.keygen(int(b))}\t{scheme.keygen_calls(int(b))}"
        case ["statebytes", b]:
            return str(scheme.state_bytes(int(b)))
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
