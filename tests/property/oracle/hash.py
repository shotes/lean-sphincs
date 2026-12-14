"""References for the hashes: hashlib, pycryptodome, FIPS 202 written out, and the sponge of evm/sphincs.py."""

#     keccak <data>                    Keccak-256, by pycryptodome.
#     shake <data> <length>            SHAKE256 read to `length` bytes, by hashlib.
#     sponge <suffix> <data> <length>  The sponge of rate 136 with any suffix byte, by `fips202.py`.
#     f <state>                        Keccak-f[1600] on 200 bytes, by `fips202.py`.
#     rc <round>                       The round constant, by Algorithm 5 of FIPS 202.
#     rho <lane>                       The rotation of lane x + 5y, by Algorithm 2.
#     pi <lane>                        Where lane x + 5y lands.
#     pad <suffix> <data>              The padded last block of `data`, which is shorter than a block.
#     pure keccak <data>               The same four, by the pure Python of evm/sphincs.py.
#     pure shake <data> <length>
#     pure sponge <suffix> <data> <length>
#     pure f <state>
#
# Bytes are in hexadecimal, `-` for none.  A state is its 200 bytes, lane x + 5y at 8 (x + 5y), little-endian.

import hashlib
import os
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import fips202  # noqa: E402
from common import tohex, unhex  # noqa: E402


def self_check():
    """`fips202.py` is itself a transcription: it must give hashlib's SHA3-256 and SHAKE256 before it judges."""
    for data in (b"", b"abc", bytes(range(135)), bytes(range(136)), bytes(200) * 3):
        assert fips202.sponge(0x06, data, 32) == hashlib.sha3_256(data).digest()
        assert fips202.sponge(0x1F, data, 300) == hashlib.shake_256(data).digest(300)
        assert fips202.sponge(0x01, data, 32) == common.keccak256(data)


def pad(suffix, data):
    block = bytearray(data) + bytes([suffix]) + bytes(135 - len(data))
    block[-1] |= 0x80
    return bytes(block)


def answer(words):
    match words:
        case ["keccak", data]:
            return tohex(common.keccak256(unhex(data)))
        case ["shake", data, length]:
            return tohex(common.shake256(unhex(data), int(length)))
        case ["sponge", suffix, data, length]:
            return tohex(fips202.sponge(int(suffix), unhex(data), int(length)))
        case ["f", state]:
            return tohex(fips202.bytes_of(fips202.keccak_f(fips202.state_of(unhex(state)))))
        case ["rc", index]:
            return str(fips202.round_constant(int(index)))
        case ["rho", lane]:
            return str(fips202.RHO[(int(lane) % 5, int(lane) // 5)])
        case ["pi", lane]:
            return str(fips202.pi_destination(int(lane)))
        case ["pad", suffix, data]:
            return tohex(pad(int(suffix), unhex(data)))
        case ["pure", "keccak", data]:
            return tohex(common.PURE_KECCAK256(unhex(data)))
        case ["pure", "shake", data, length]:
            return tohex(common.PURE_SHAKE256(unhex(data), int(length)))
        case ["pure", "sponge", suffix, data, length]:
            return tohex(common.PURE_SPONGE(unhex(data), int(suffix), int(length)))
        case ["pure", "f", state]:
            return tohex(fips202.bytes_of(common.PURE_KECCAK_F(fips202.state_of(unhex(state)))))
    return "error unknown command"


if __name__ == "__main__":
    self_check()
    common.serve(answer)
