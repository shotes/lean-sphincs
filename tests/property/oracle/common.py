"""What the oracles share: the line protocol, and the repository's Python signer run with native hashes."""

import hashlib
import os
import sys

from Crypto.Hash import keccak

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, "..", "..", ".."))
# The interpreter runs isolated, so the repository's modules are put on the path here.
sys.path[:0] = [HERE, os.path.join(ROOT, "evm"), os.path.join(ROOT, "scripts")]

import scheme  # noqa: E402
import sphincs  # noqa: E402

# The two sponges of sphincs.py as it wrote them, in pure Python.
PURE_KECCAK256 = sphincs.keccak256
PURE_SHAKE256 = sphincs.shake256
PURE_SPONGE = sphincs.sponge
PURE_KECCAK_F = sphincs.keccak_f

# Every Keccak-256 input since the log was last cleared, when it is a list.
LOG = None


def keccak256(data):
    if LOG is not None:
        LOG.append(bytes(data))
    return keccak.new(digest_bits=256, data=data).digest()


def shake256(data, length):
    return hashlib.shake_256(data).digest(length)


# The two names are looked up by sphincs.py at every call, as evm/gen.py relies on: its scheme runs on native hashes.
sphincs.keccak256 = keccak256
sphincs.shake256 = shake256


def logged(run):
    """The answer of `run` and the Keccak-256 inputs it hashed, in order."""
    global LOG
    LOG = []
    try:
        return run(), LOG
    finally:
        LOG = None


def unhex(word):
    return b"" if word == "-" else bytes.fromhex(word)


def tohex(data):
    return bytes(data).hex() if data else "-"


def serve(answer):
    """Answer each line of the input with one line: `answer` takes the words of a command."""
    for line in sys.stdin:
        words = line.rstrip("\n").split("\t")
        try:
            out = answer(words)
        except Exception as error:  # A reference that refuses says so in its answer.
            text = f"{type(error).__name__} {error}".replace("\n", " ").replace("\t", " ")
            out = "error " + text
        sys.stdout.write(out + "\n")
        sys.stdout.flush()
