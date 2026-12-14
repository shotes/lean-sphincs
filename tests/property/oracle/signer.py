"""Keys and signatures for the drivers, made with evm/sphincs.py on native hashes."""

# A key is named `<seed>:<b>:<offset>`.
#
# With the offset `-` it is the key of `sphincs.keygen(seed, b)`, signed with `sphincs.sign`: the signer keeps the
# first 2^b leaves of the top tree.
#
# With an offset it keeps the 2^b top leaves from `offset * 2^b` on, under siblings that are any bytes, as the
# single-leaf keys of evm/gen.py do: a verifier cannot tell which leaves a signer kept, so these keys reach every
# top leaf without a key generation of 2^18 leaves.  Its signer is `sphincs.sign` with the kept leaves moved.

import common
from common import sphincs

N, K, A, V, W, T, LAYERS = sphincs.N, sphincs.K, sphincs.A, sphincs.V, sphincs.W, sphincs.T, sphincs.LAYERS
TOP = LAYERS[2]
FORS_END = N + K * (A + 1) * N
WOTS = 4 + V * N

KEYS = {}


def keygen(seed, b):
    """`sphincs.keygen` at any `b`: its check names the two profiles, and reads the names at the call."""
    saved = sphincs.STANDARD
    sphincs.STANDARD = b
    try:
        return sphincs.keygen(seed, b)
    finally:
        sphincs.STANDARD = saved


def window_keygen(seed, b, offset):
    """The key that keeps the top leaves `offset * 2^b` to `(offset + 1) * 2^b - 1`."""
    tag = seed + b"window" + offset.to_bytes(4, "big")
    o = sphincs.shake256(sphincs.TAG + bytes(6) + bytes([b]) + sphincs.adrs(0, 0, sphincs.KEYS) + tag, N + 32)
    P, prf = o[:N], o[N:]
    node = sphincs.tree_node(P, 2, 0)
    first = offset << b
    leaves = [sphincs.wots_pk(P, seed, 2, 0, first + j) for j in range(2**b)]
    kept = sphincs.merkle(leaves, lambda z, i, x: node(z, (first >> z) + i, x))
    siblings = sphincs.secrets(P, seed, TOP - b, sphincs.adrs(2, 0, sphincs.SURROGATE)) if b < TOP else []
    root = sphincs.climb(kept[b][0], offset, siblings, lambda z, i, x: node(b + z, i, x))
    return P + root, (seed, P, prf, root, b, kept, siblings)


def parse(name):
    seed, b, offset = name.split(":")
    return common.unhex(seed), int(b), None if offset == "-" else int(offset)


def key(name):
    """The public and the secret key of a name, kept for the next call."""
    if name not in KEYS:
        if len(KEYS) >= 256:
            KEYS.clear()
        seed, b, offset = parse(name)
        KEYS[name] = keygen(seed, b) if offset is None else window_keygen(seed, b, offset)
    return KEYS[name]


def sign(name, m, root=None):
    """A signature of `m` by the key; with `root`, signed as the key of that root, which is not the key's."""
    pk, (seed, P, prf, key_root, b, kept, siblings) = key(name)
    _, _, offset = parse(name)
    root = key_root if root is None else root
    if offset is None:
        return sphincs.sign((seed, P, prf, root, b, kept, siblings), m)
    # The randomizer: the first from R0 on whose top leaf is one of the kept.
    R0 = int.from_bytes(sphincs.keccak256(prf + P + sphincs.FRAME + m)[:N], "big")
    i = 0
    while True:
        R = ((R0 + i) % 2 ** (8 * N)).to_bytes(N, "big")
        index, indices = sphincs.digest(R, P, root, m)
        if sphincs.position(index, 2)[1] >> b == offset:
            break
        i += 1
    M, fors = sphincs.fors_sign(P, seed, *sphincs.position(index, 0), indices)
    sig = R + fors
    for layer in range(3):
        tree, leaf = sphincs.position(index, layer)
        sig += sphincs.wots_sign(P, seed, layer, tree, leaf, M)
        if layer < 2:
            leaves = [sphincs.wots_pk(P, seed, layer, tree, j) for j in range(2 ** LAYERS[layer])]
            levels = sphincs.merkle(leaves, sphincs.tree_node(P, layer, tree))
            path, M = [levels[z][(leaf >> z) ^ 1] for z in range(LAYERS[layer])], levels[-1][0]
        else:
            local = leaf - (offset << b)
            path = [kept[z][(local >> z) ^ 1] for z in range(b)] + siblings
        sig += b"".join(path)
    return sig


def layers(pk, m, sig):
    """For each layer of a signature: where its one-time signature starts, what it signs, and its position."""
    P, root = pk[:N], pk[N:]
    index, indices = sphincs.digest(sig[:N], P, root, m)
    M = sphincs.fors_pk_from_sig(P, *sphincs.position(index, 0), indices, sig[N:FORS_END])
    at, out = FORS_END, []
    for layer, height in enumerate(LAYERS):
        tree, leaf = sphincs.position(index, layer)
        out.append((at, M, tree, leaf))
        M = sphincs.wots_pk_from_sig(P, layer, tree, leaf, M, sig[at : at + WOTS])
        if M is None:
            break
        at += WOTS
        M = sphincs.climb(M, leaf, sphincs.chunks(sig[at : at + height * N], N), sphincs.tree_node(P, layer, tree))
        at += height * N
    return out


def resign(name, m, sig, layer, total, skip, counter_only, start=0):
    """The signature with the one-time signature of a layer made again, at another counter.

    The counter is the first from `start`, not the signature's own, after `skip` others, whose digits sum to
    `total`.  With `counter_only` the chain values stay those of the signature, so they no longer fit the digits."""
    pk, (seed, P, _, _, _, _, _) = key(name)
    at, M, tree, leaf = layers(pk, m, sig)[layer]
    own = int.from_bytes(sig[at : at + 4], "big")
    c = start
    while True:
        x = sphincs.digits(P, layer, tree, leaf, M, sphincs.be32(c))
        if c != own and sum(x) == total:
            if skip == 0:
                break
            skip -= 1
        c += 1
    if counter_only:
        return sig[:at] + sphincs.be32(c) + sig[at + 4 :]
    starts = sphincs.wots_secrets(P, seed, layer, tree, leaf)
    values = b"".join(sphincs.chain(P, layer, tree, leaf, i, starts[i], 0, x[i]) for i in range(V))
    return sig[:at] + sphincs.be32(c) + values + sig[at + WOTS :]


def digit_counts(pk, m, sig):
    """How often each digit occurs in the codes of the three layers of a signature whose sums are right."""
    counts = [0] * W
    P = pk[:N]
    found = layers(pk, m, sig)
    assert len(found) == 3
    for layer, (at, M, tree, leaf) in enumerate(found):
        for digit in sphincs.digits(P, layer, tree, leaf, M, sig[at : at + 4]):
            counts[digit] += 1
    return counts
