"""Keccak-f[1600] and its sponge, written from FIPS 202 step by step, apart from Lean and from evm/sphincs.py."""

# The state is A[x][y], a lane of 64 bits for each of the 25 pairs (FIPS 202, Section 3.1.2).
# Lane (x, y) is word x + 5y of the 200 bytes of the state, little-endian (Section 3.1.2 and Appendix B.1).

MASK = 2**64 - 1


def rotl(lane, n):
    n %= 64
    return ((lane << n) | (lane >> (64 - n))) & MASK


def rc_bit(t):
    """Algorithm 5: the bit rc(t) of the round constants."""
    if t % 255 == 0:
        return 1
    r = [1, 0, 0, 0, 0, 0, 0, 0]
    for _ in range(t % 255):
        r = [0] + r
        r[0] ^= r[8]
        r[4] ^= r[8]
        r[5] ^= r[8]
        r[6] ^= r[8]
        r = r[:8]
    return r[0]


def round_constant(i):
    """Algorithm 6, steps 2 and 3: the round constant of round i."""
    rc = 0
    for j in range(7):
        rc |= rc_bit(j + 7 * i) << (2**j - 1)
    return rc


def rho_offsets():
    """Algorithm 2: the rotation of lane (x, y)."""
    offsets = {(0, 0): 0}
    x, y = 1, 0
    for t in range(24):
        offsets[(x, y)] = (t + 1) * (t + 2) // 2 % 64
        x, y = y, (2 * x + 3 * y) % 5
    return offsets


RHO = rho_offsets()
ROUND_CONSTANTS = [round_constant(i) for i in range(24)]


def theta(a):
    c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
    d = [c[(x - 1) % 5] ^ rotl(c[(x + 1) % 5], 1) for x in range(5)]
    return [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]


def rho(a):
    return [[rotl(a[x][y], RHO[(x, y)]) for y in range(5)] for x in range(5)]


def pi(a):
    return [[a[(x + 3 * y) % 5][x] for y in range(5)] for x in range(5)]


def chi(a):
    return [[a[x][y] ^ (~a[(x + 1) % 5][y] & MASK & a[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]


def iota(a, i):
    a = [column[:] for column in a]
    a[0][0] ^= ROUND_CONSTANTS[i]
    return a


def keccak_f(lanes):
    """The permutation on 25 lanes, lane (x, y) at index x + 5y."""
    a = [[lanes[x + 5 * y] for y in range(5)] for x in range(5)]
    for i in range(24):
        a = iota(chi(pi(rho(theta(a)))), i)
    return [a[x][y] for y in range(5) for x in range(5)]


def pi_destination(i):
    """Where lane i = x + 5y lands under pi: the index of (y, 2x + 3y)."""
    x, y = i % 5, i // 5
    return y + 5 * ((2 * x + 3 * y) % 5)


def state_of(data):
    return [int.from_bytes(data[8 * i : 8 * i + 8], "little") for i in range(25)]


def bytes_of(lanes):
    return b"".join(lane.to_bytes(8, "little") for lane in lanes)


def sponge(suffix, data, length, rate=136):
    """The sponge of rate `rate` bytes: `suffix` holds the domain bits and the first bit of pad10*1."""
    padded = bytearray(data) + bytes([suffix])
    padded += bytes(-len(padded) % rate)
    padded[-1] |= 0x80
    lanes = [0] * 25
    for at in range(0, len(padded), rate):
        block = state_of(bytes(padded[at : at + rate]) + bytes(200 - rate))
        lanes = keccak_f([lane ^ word for lane, word in zip(lanes, block)])
    out = bytes_of(lanes)[:rate]
    while len(out) < length:
        lanes = keccak_f(lanes)
        out += bytes_of(lanes)[:rate]
    return out[:length]
