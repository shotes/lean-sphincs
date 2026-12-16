#!/usr/bin/env python3
"""Runs evm/src/LeanSphincs.sol's runtime (from evm/out) and evm/asm/LeanSphincsAsm.bin side by side on the
execution specification's Cancun EVM, and requires the same status, the same output and the same Keccak-256
inputs, call by call.

    <python with ethereum-execution and pycryptodome> evm/asm/difftest.py [tampered calls per vector]

The calls: the test vectors of test/LeanSphincs.t.sol (accepted and refused), each with random tampering (a bit of
the signature, of P, of the root, of m0, of m1, low bytes that must be zero), and calldata encodings: other offsets,
padding, trailing bytes, other lengths, short calldata, another selector, a value."""

import dataclasses
import importlib
import json
import os
import random
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EVM = os.path.dirname(HERE)

from ethereum_types.bytes import Bytes20, Bytes32  # noqa: E402
from ethereum_types.numeric import U64, U256, Uint  # noqa: E402

FORK = "ethereum.forks.cancun"
vm = importlib.import_module(FORK + ".vm")
interpreter = importlib.import_module(FORK + ".vm.interpreter")
state_module = importlib.import_module(FORK + ".state")
fork_types = importlib.import_module(FORK + ".fork_types")
exceptions = importlib.import_module(FORK + ".vm.exceptions")
keccak_instruction = importlib.import_module(FORK + ".vm.instructions.keccak")

CALLER = bytes.fromhex("ca" * 20)
TARGET = bytes.fromhex("c0de" * 10)
GAS = 30_000_000
SELECTOR = bytes.fromhex("f2fd7e98")
N, SIG_LEN = 20, 6772

ORIGINAL = bytes.fromhex(json.load(open(os.path.join(EVM, "out", "LeanSphincs.sol", "LeanSphincs.json")))
                         ["deployedBytecode"]["object"][2:])
OPTIMIZED = open(sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "LeanSphincsAsm.bin"), "rb").read()


def build(cls, values):
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


def call(code, data, value=0):
    """status, output, gas used by the frame, Keccak inputs (of every frame)."""
    state = state_module.State()
    if value:
        state_module.set_account(state, Bytes20(CALLER), fork_types.Account(Uint(0), U256(value), b""))
    state_module.set_account(state, Bytes20(TARGET), fork_types.Account(Uint(1), U256(0), code))
    block_env = build(vm.BlockEnvironment, {
        "chain_id": U64(1), "state": state, "block_gas_limit": Uint(GAS), "block_hashes": [],
        "coinbase": Bytes20(bytes(20)), "number": Uint(1000), "time": U256(1_700_000_000),
        "base_fee_per_gas": Uint(7), "prev_randao": Bytes32(b"\x11" * 32), "excess_blob_gas": U64(0),
        "parent_beacon_block_root": Bytes32(b"\x22" * 32)})
    tx_env = build(vm.TransactionEnvironment, {
        "origin": Bytes20(CALLER), "gas_price": Uint(10), "gas": Uint(GAS), "access_list_addresses": set(),
        "access_list_storage_keys": set(), "transient_storage": state_module.TransientStorage(),
        "blob_versioned_hashes": (), "index_in_block": Uint(0), "tx_hash": None, "traces": []})
    message = build(vm.Message, {
        "block_env": block_env, "tx_env": tx_env, "caller": Bytes20(CALLER), "target": Bytes20(TARGET),
        "current_target": Bytes20(TARGET), "gas": Uint(GAS), "value": U256(value), "data": data,
        "code_address": Bytes20(TARGET), "code": code, "depth": Uint(0), "should_transfer_value": value > 0,
        "is_static": value == 0, "accessed_addresses": {Bytes20(CALLER), Bytes20(TARGET)},
        "accessed_storage_keys": set(), "parent_evm": None})
    inputs = []
    real = keccak_instruction.keccak256

    def logging(preimage):
        inputs.append(bytes(preimage))
        return real(preimage)

    keccak_instruction.keccak256 = logging
    try:
        evm = interpreter.process_message(message)
    finally:
        keccak_instruction.keccak256 = real
    if evm.error is None:
        status = "ok"
    elif isinstance(evm.error, exceptions.Revert):
        status = "revert"
    else:
        status = "halt:" + type(evm.error).__name__
    return status, bytes(evm.output), GAS - int(evm.gas_left), inputs


def vectors():
    text = open(os.path.join(EVM, "test", "LeanSphincs.t.sol")).read()
    word = r"0x(\w{64})"
    accepted = re.findall(rf'check\("(\w+)", {word}, {word}, {word}, {word},\s*hex"(\w+)"\)', text)
    refused = re.findall(rf'refused\(abi\.encodeCall\(v\.verify, \({word}, {word}, {word}, {word},\s*hex"(\w+)"\)\), '
                         rf'"(\w+): accepted"\)', text)
    out = [(label, *(bytes.fromhex(x) for x in rest), True) for label, *rest in accepted]
    out += [(label, *(bytes.fromhex(x) for x in rest), False) for *rest, label in refused]
    return out


def encode(P, root, m0, m1, sig, offset=0xA0, gap=b"", length=None, pad=None, extra=b""):
    length = len(sig) if length is None else length
    pad = bytes(-len(sig) % 32) if pad is None else pad
    return (SELECTOR + P + root + m0 + m1 + offset.to_bytes(32, "big") + gap + length.to_bytes(32, "big") + sig
            + pad + extra)


failures = 0
gas = []


def compare(what, data, value=0, expect=None):
    global failures
    a = call(ORIGINAL, data, value)
    b = call(OPTIMIZED, data, value)
    same = a[0] == b[0] and a[1] == b[1] and (a[0] != "ok" or a[3] == b[3])
    if expect is not None and not (a[0] == "ok" and a[1] == (b"\0" * 31 + bytes([expect]))):
        print("UNEXPECTED (original):", what, a[0], a[1].hex())
        failures += 1
    if not same:
        failures += 1
        first = next((i for i, (x, y) in enumerate(zip(a[3], b[3])) if x != y), min(len(a[3]), len(b[3])))
        print("DIFFERS:", what, a[0], b[0], a[1].hex(), b[1].hex(), "hashes", len(a[3]), len(b[3]),
              "first differing hash", first)
    return a, b


def main():
    random.seed(int(os.environ.get("SEED", "1")))
    tampered = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    vs = vectors()
    print("vectors:", len(vs), "original", len(ORIGINAL), "bytes, optimized", len(OPTIMIZED), "bytes")
    for label, P, root, m0, m1, sig, ok in vs:
        a, b = compare(label, encode(P, root, m0, m1, sig), expect=ok)
        if ok:
            gas.append((label, a[2], b[2]))
        words = [bytearray(P), bytearray(root), bytearray(m0), bytearray(m1), bytearray(sig)]
        for _ in range(tampered if ok else 2):
            w = [bytearray(x) for x in words]
            which = random.choice([0, 1, 2, 3, 4, 4, 4, 4])
            i = random.randrange(len(w[which]))
            w[which][i] ^= 1 << random.randrange(8)
            compare(f"{label} tampered part {which} byte {i}", encode(*map(bytes, w)), expect=False if ok else None)
        if not ok:
            continue
        # encodings
        compare(label + " offset 0xc0", encode(P, root, m0, m1, sig, offset=0xC0, gap=b"\xff" * 32), expect=True)
        compare(label + " offset 0x100", encode(P, root, m0, m1, sig, offset=0x100, gap=os.urandom(96)), expect=True)
        compare(label + " padding byte", encode(P, root, m0, m1, sig, pad=b"\0" * 11 + b"\1"), expect=True)
        compare(label + " no padding", encode(P, root, m0, m1, sig, pad=b""), expect=True)
        compare(label + " trailing", encode(P, root, m0, m1, sig, extra=b"\1"), expect=True)
        compare(label + " length - 1", encode(P, root, m0, m1, sig, length=SIG_LEN - 1), expect=False)
        compare(label + " length + 1", encode(P, root, m0, m1, sig, length=SIG_LEN + 1, pad=b""))
        compare(label + " length + 1 padded", encode(P, root, m0, m1, sig, length=SIG_LEN + 1), expect=False)
        compare(label + " short sig", encode(P, root, m0, m1, sig[:-1]), expect=False)
        compare(label + " long sig", encode(P, root, m0, m1, sig + b"\0"), expect=False)
        full = encode(P, root, m0, m1, sig)
        compare(label + " truncated by 1", full[:4 + 0xA0 + 32 + SIG_LEN - 1])
        compare(label + " exactly to the end", full[:4 + 0xA0 + 32 + SIG_LEN], expect=True)
        compare(label + " value", full, value=1)
        compare(label + " selector", b"\xf2\xfd\x7e\x99" + full[4:])
        compare(label + " offset 2^64", encode(P, root, m0, m1, sig, offset=1 << 64))
        compare(label + " offset beyond", encode(P, root, m0, m1, sig, offset=0x10000))
        compare(label + " length 2^64", encode(P, root, m0, m1, sig, length=1 << 64))
        for low in range(3):        # the low bytes of P, the root, m1
            ws = [bytearray(P), bytearray(root), bytearray(m1)]
            ws[low][-1] ^= 1
            compare(f"{label} low byte {low}", encode(bytes(ws[0]), bytes(ws[1]), m0, bytes(ws[2]), sig), expect=False)
    for data in [b"", b"\xf2", b"\xf2\xfd\x7e", SELECTOR, SELECTOR + bytes(0x9F), SELECTOR + bytes(0xA0),
                 SELECTOR + bytes(0xA0) + bytes(32), SELECTOR + bytes(4 * 32) + (0xA0).to_bytes(32, "big"),
                 SELECTOR + bytes(4 * 32) + (0xA0).to_bytes(32, "big") + bytes(32)]:
        compare("short calldata %d" % len(data), data)
    for label, g0, g1 in gas:
        print(f"{label:28s} original {g0:7d}  optimized {g1:7d}  saved {g0 - g1:6d} ({100 * (g0 - g1) / g0:.1f}%)")
    print("FAILURES:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
