#!/usr/bin/env python3
"""The derivation of wallet/key-derivation.md and its test vectors: from a BIP-39 recovery phrase to the seed S.

    python3 wallet/key_derivation.py            checks itself on SLIP-0010's and BIP-39's published vectors, then
                                                prints the seeds of the document
    python3 wallet/key_derivation.py --pk       also the public keys, by evm/sphincs.py: seconds with pycryptodome
                                                (as evm/gen.py runs it), minutes with --pure (its own sponges)
    python3 wallet/key_derivation.py --check    --pk, and exits 1 if the document lacks one of the values

The derivation needs Python's standard library only and shares no code with evm/sphincs.py.
"""
import hashlib
import hmac
import os
import struct
import sys
import unicodedata
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
LABEL = b"leanSPHINCS seed"                 # the master key string: 16 ASCII bytes
PURPOSE = 44
SCHEME = zlib.crc32(b"leanSPHINCS")          # 1272979177 = 0x4BE01EE9
FIXED = 0                                    # the fourth level: always 0
HARDENED = 1 << 31


def bip39_seed(words, passphrase=""):
    """The BIP-39 seed B of a phrase of 24 words (rule 5 of the document: a phrase of another length is refused).
    The words are not checked against a wordlist or for BIP-39's checksum."""
    if len(words.split()) != 24:
        raise ValueError("the recovery phrase must have 24 words")
    password = unicodedata.normalize("NFKD", words).encode("utf-8")
    salt = unicodedata.normalize("NFKD", "mnemonic" + passphrase).encode("utf-8")
    return hashlib.pbkdf2_hmac("sha512", password, salt, 2048, 64)


def root(B, label=LABEL):
    i = hmac.new(label, B, hashlib.sha512).digest()
    return i[:32], i[32:]


def child(k, c, index):
    if not 0 <= index < HARDENED:
        raise ValueError("a level's index is below 2^31: the hardening bit is added here")
    i = hmac.new(c, b"\x00" + k + struct.pack(">I", HARDENED + index), hashlib.sha512).digest()
    return i[:32], i[32:]


def derive(B, path, label=LABEL):
    """The (k, c) of the root and of every level of path (a list of indices without the hardening bit)."""
    nodes = [root(B, label)]
    for index in path:
        nodes.append(child(*nodes[-1], index))
    return nodes


def path_of(account=0, index=0):
    return [PURPOSE, SCHEME, account, FIXED, index]


def seed(B, account=0, index=0):
    """The scheme's 32-byte key-generation seed S of an account's key number index."""
    return derive(B, path_of(account, index))[-1][0]


ABANDON = " ".join(["abandon"] * 23 + ["art"])
GLORY = ("glory promote mansion idle axis finger extra february uncover one trip resource lawn turtle enact "
         "monster seven myth punch hobby comfort wild raise skin")


def self_checks():
    def eq(got, want, what):
        got = got.hex() if isinstance(got, bytes) else got
        if got != want:
            sys.exit(f"SELF-CHECK FAILED: {what}\n  got  {got}\n  want {want}")

    # SLIP-0010's published test vectors 1 and 2 for this hardened derivation. SLIP-0010 computes them under a
    # master key string of its own, which is used for these two checks and nowhere else.
    n = derive(bytes.fromhex("000102030405060708090a0b0c0d0e0f"), [0], b"ed25519 seed")
    eq(n[0][0], "2b4be7f19ee27bbf30c667b642d5f4aa69fd169872f8fc3059c08ebae2eb19e7", "SLIP-0010 vector 1, m, key")
    eq(n[0][1], "90046a93de5380a72b5e45010748567d5ea02bbf6522f979e05c0d8d8ca9fffb", "SLIP-0010 vector 1, m, chain code")
    eq(n[1][0], "68e0fe46dfb67e368c75379acec591dad19df3cde26e63b93a8e704f1dade7a3", "SLIP-0010 vector 1, m/0', key")
    eq(n[1][1], "8b59aa11380b624e81507a27fedda59fea6d0b779a778918a2fd3590e16e9c69", "SLIP-0010 vector 1, m/0', chain code")
    n = derive(bytes.fromhex("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e"
                             "7b7875726f6c696663605d5a5754514e4b484542"), [0, 2147483647], b"ed25519 seed")
    eq(n[0][0], "171cb88b1b3c1db25add599712e36245d75bc65a1a5c9e18d76f9f2b1eab4012", "SLIP-0010 vector 2, m, key")
    eq(n[1][0], "1559eb2bbec5790b0c65d8693e4d0875b1747f4970ae8b650486ed7470845635", "SLIP-0010 vector 2, m/0', key")
    eq(n[2][0], "ea4f5bfe8694d8bb74b7b59404632fd5968b774ed545e810de9c32a4fb4192f4", "SLIP-0010 vector 2, m/0'/2147483647', key")
    eq(n[2][1], "138f0b2551bcafeca6ff2aa88ba8ed0ed8de070841f0c4ef0165df8181eaad7f", "SLIP-0010 vector 2, its chain code")
    # BIP-39: this mnemonic's seed without a passphrase, and its published vector with the passphrase TREZOR
    eq(bip39_seed(ABANDON), "408b285c123836004f4b8842c89324c1f01382450c0d439af345ba7fc49acf70"
                            "5489c6fc77dbd4e3dc1dd8cc6bc9f043db8ada1e243c4a0eafb290d399480840", "BIP-39 seed, no passphrase")
    eq(bip39_seed(ABANDON, "TREZOR"), "bda85446c68413707090a52022edd26a1c9462295029f2e60cd7c4f2bbd30971"
                                      "70af7a4d73245cafa9c3cca8d561a7c3de6f5d4a10be8ed2a5e608d68f92fcc8", "BIP-39 seed, TREZOR")
    for short in (12, 15, 18, 21, 23, 25):            # rule 5: 24 words, nothing else
        try:
            bip39_seed(" ".join(["abandon"] * short))
        except ValueError:
            continue
        sys.exit(f"SELF-CHECK FAILED: a phrase of {short} words was not refused")
    eq(SCHEME, 1272979177, "CRC-32 of leanSPHINCS")
    eq(" ".join(f"{HARDENED + w:08X}" for w in path_of()), "8000002C CBE01EE9 80000000 80000000 80000000", "the path's words")


def reference(pure):
    """keygen of evm/sphincs.py for the standard profile, with the hashes evm/gen.py gives it unless pure."""
    sys.path.insert(0, os.path.join(HERE, "..", "evm"))
    import sphincs
    how = "its own sponges"
    if not pure:
        try:
            from Crypto.Hash import keccak
            sphincs.keccak256 = lambda data: keccak.new(digest_bits=256, data=data).digest()
            sphincs.shake256 = lambda data, length: hashlib.shake_256(data).digest(length)
            how = "pycryptodome's Keccak-256 and hashlib's SHAKE256"
        except ImportError:
            pass
    return (lambda S: sphincs.keygen(S, sphincs.STANDARD)[0]), sphincs.STANDARD, how


def main():
    self_checks()
    print("self-checks pass: SLIP-0010's vectors 1 and 2 for the hardened derivation, BIP-39 (2), 24 words only, "
          "the scheme's number, the path's words")
    check = "--check" in sys.argv
    keygen = None
    if check or "--pk" in sys.argv:
        keygen, profile, how = reference("--pure" in sys.argv)
        print(f"public keys: evm/sphincs.py with {how}, profile {profile}")
    values = []         # (what, hex): what the document holds

    def show(what, value, indent="  "):
        values.append((what, value))
        print(f"{indent}{what:<34}{value}")

    print(f"\npath m/{PURPOSE}'/{SCHEME}'/account'/{FIXED}'/index'; label bytes {LABEL.hex(' ')}")
    for name, phrase, passphrase, full in (("1", ABANDON, "", True), ("2", ABANDON, "TREZOR", False), ("3", GLORY, "", False)):
        B = bip39_seed(phrase, passphrase)
        nodes = derive(B, path_of())
        print(f"\nvector {name}: {phrase.split()[0]} ... {phrase.split()[-1]}, passphrase {passphrase!r}")
        if name != "3":
            show("B, first half", B[:32].hex())
            show("B, second half", B[32:].hex())
        if full:
            show("root k", nodes[0][0].hex())
            show("root c", nodes[0][1].hex())
            for depth, level in enumerate(("44'", "scheme", "account", "fixed"), 1):
                show(f"k, {level}", nodes[depth][0].hex())
        show("S", nodes[-1][0].hex())
        if keygen:
            show("public key", keygen(nodes[-1][0]).hex())
        if full:
            show("S of account 1, index 0", seed(B, 1, 0).hex())
            show("S of account 0, index 1", seed(B, 0, 1).hex())
    if check:
        text = open(os.path.join(HERE, "key-derivation.md")).read()
        missing = [what for what, value in values if value not in text]
        if missing:
            sys.exit("wallet/key-derivation.md lacks: " + ", ".join(missing))
        print(f"\nok: wallet/key-derivation.md holds the {len(values)} values above")


if __name__ == "__main__":
    main()
