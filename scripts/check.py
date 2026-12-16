#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs Go or GEAS for `make -C evm check`, no pip deps)
    python3 scripts/check.py --write    writes formal/StatementsCheck.lean
    python3 scripts/check.py --built    records the Lean sources as built: run it after `lake build` succeeds

Checks:
- formal/BUILT matches the current Lean sources;
- formal/StatementsCheck.lean matches scripts/scheme.py;
- evm/sphincs.py, evm/asm/main.eas, and evm/src/LeanSphincs.sol parameters match scripts/scheme.py;
- evm/sphincs.py verifies the shared KAT vector in evm/test/LeanSphincs.t.sol;
- `make -C evm check` passes (geas formatting, zero stack-comment warnings, bytecode/*.hex match asm/*.eas);
- evm/src/LeanSphincs.sol (RUNTIME_CODEHASH) matches evm/bytecode/leansphincs.hex.
"""

import glob
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EVM = os.path.join(ROOT, "evm")
sys.path[:0] = [HERE, EVM]
import scheme as S
import sphincs

errors = []


def check(ok, what):
    if not ok:
        errors.append(what)


def read(*path):
    return open(os.path.join(ROOT, *path)).read()


# ---------------------------------------------------------------- formal/BUILT: the Lean sources of the last build

FORMAL = os.path.join(ROOT, "formal")
sources = sorted(p for p in glob.glob(os.path.join(FORMAL, "**", "*.lean"), recursive=True) if "/.lake/" not in p)
built = hashlib.sha256(b"".join(open(p, "rb").read() for p in sources)).hexdigest() + "\n"
if "--built" in sys.argv:
    open(os.path.join(FORMAL, "BUILT"), "w").write(built)
    sys.exit(0)
check(os.path.exists(os.path.join(FORMAL, "BUILT")) and read("formal", "BUILT") == built,
      "formal/ changed since the build that formal/BUILT records: build it, then `scripts/check.py --built`")

# ---------------------------------------------------------------- formal/StatementsCheck.lean

standard, automated = S.PROFILES


def parameters(key, profile):
    fields = dict(signatureLimit=S.LIMITS[profile["kept"]], totalHeight=S.HEIGHT, numLayers=len(S.LAYERS), lowerHeight=S.LOWER[0],
                  subtreeHeight=S.reach(profile["kept"]), forsTrees=S.FORS_TREES, forsHeight=S.FORS_HEIGHT, hashBytes=S.N,
                  numChains=S.CHAINS, winternitzBits=S.CHAIN_LENGTH.bit_length() - 1, targetSum=S.TARGET_SUM)
    return "".join(f"example : @leanSphincs.Params.{f} leanSphincs.{key} = {v} := rfl\n" for f, v in fields.items())


figures = {
    "BITS": S.BITS, "MESSAGE_BITS": 8 * S.MESSAGE, "SIZE": S.SIZE, "VERIFY": S.VERIFY,
    "KEYGEN_STANDARD": S.keygen(standard["kept"]), "KEYGEN_AUTOMATED": S.keygen(automated["kept"]),
    "KEYGEN_CALLS_STANDARD": S.keygen_calls(standard["kept"]), "KEYGEN_CALLS_AUTOMATED": S.keygen_calls(automated["kept"]),
    "LIMIT_STANDARD": S.LIMITS[standard["kept"]], "LIMIT_AUTOMATED": S.LIMITS[automated["kept"]],
    "PARAMETERS": parameters("standardUsersKey", standard) + "\n" + parameters("automatedUsersKey", automated),
}
statements = read("scripts", "StatementsCheck.lean.in")
for name, value in figures.items():
    statements = statements.replace("@%s@" % name, str(value))

if "--write" in sys.argv:
    full = os.path.join(ROOT, "formal", "StatementsCheck.lean")
    if not os.path.exists(full) or read("formal", "StatementsCheck.lean") != statements:
        open(full, "w").write(statements)
        print("written: formal/StatementsCheck.lean")
    sys.exit(0)

now = read("formal", "StatementsCheck.lean") if os.path.exists(os.path.join(ROOT, "formal", "StatementsCheck.lean")) else ""
if now != statements:
    check(False, "formal/StatementsCheck.lean is stale: run `python3 scripts/check.py --write`")

# ---------------------------------------------------------------- evm/ parameters, KAT, assembly, bytecode & wrapper

check(sphincs.N == S.N
      and sphincs.LAYERS == tuple(reversed(S.LAYERS))
      and (sphincs.K, sphincs.A) == (S.FORS_TREES, S.FORS_HEIGHT)
      and (sphincs.V, sphincs.W, sphincs.T) == (S.CHAINS, S.CHAIN_LENGTH, S.TARGET_SUM)
      and sphincs.MSG_LEN == S.MESSAGE
      and sphincs.SIG == S.SIZE
      and (sphincs.STANDARD, sphincs.AUTOMATED) == (S.STANDARD, S.AUTOMATED)
      and len(sphincs.FRAME) == S.FRAME,
      "evm/sphincs.py parameters do not match scripts/scheme.py")

asm_src = read("evm", "asm", "main.eas")
asm_expected = {
    "N": str(S.N),
    "ADRS_BYTES": str(S.ADRS),
    "FORS_K": str(S.FORS_TREES),
    "FORS_A": str(S.FORS_HEIGHT),
    "WOTS_V": str(S.CHAINS),
    "WOTS_TARGET_SUM": str(S.TARGET_SUM),
    "H_L0": str(S.LAYERS[2]),
    "H_L1": str(S.LAYERS[1]),
    "H_L2": str(S.LAYERS[0]),
    "MSG_BYTES": str(S.MESSAGE),
    "FRAME_WORD": "0x" + sphincs.FRAME.hex() + "00" * (32 - len(sphincs.FRAME)),
}
for name, want in asm_expected.items():
    m = re.search(rf"^#define\s+{name}\s*=\s*([^;\n]+?)\s*(?:;.*)?$", asm_src, re.M)
    check(m is not None and m.group(1).strip().lower() == want.lower(),
          f"evm/asm/main.eas #define {name} does not match {want}")

test_src = read("evm", "test", "LeanSphincs.t.sol")
m_kat = re.search(
    r'function pythonKey0_0\(\).*?pk = hex"([0-9a-fA-F]+)";\s*message = hex"([0-9a-fA-F]+)";\s*sig = hex"([0-9a-fA-F]+)";',
    test_src,
    re.S,
)
check(m_kat is not None, "could not locate pythonKey0_0() KAT in evm/test/LeanSphincs.t.sol")
if m_kat is not None:
    kat_pk, kat_msg, kat_sig = (bytes.fromhex(g) for g in m_kat.groups())
    check(sphincs.verify(kat_pk, kat_msg, kat_sig),
          "evm/sphincs.py rejected pythonKey0_0() KAT from evm/test/LeanSphincs.t.sol")
    check(not sphincs.verify(kat_pk, kat_msg, kat_sig[:-1] + bytes([kat_sig[-1] ^ 1])),
          "evm/sphincs.py accepted tampered pythonKey0_0() KAT")

make_check = subprocess.run(["make", "-C", EVM, "check"], capture_output=True, text=True)
check(make_check.returncode == 0, f"`make -C evm check` failed:\n{make_check.stdout}{make_check.stderr}")

runtime = bytes.fromhex(read("evm", "bytecode", "leansphincs.hex"))
runtime_codehash = "0x" + sphincs.keccak256(runtime).hex()
lib_src = read("evm", "src", "LeanSphincs.sol")
for name, want in [("PUBLIC_KEY_BYTES", 2 * S.N), ("MESSAGE_BYTES", S.MESSAGE), ("SIGNATURE_BYTES", S.SIZE)]:
    m = re.search(rf"\b{name}\s*=\s*(\d+)\s*;", lib_src)
    check(m is not None and int(m.group(1)) == want,
          f"evm/src/LeanSphincs.sol {name} does not match {want}")
m_hash = re.search(r"RUNTIME_CODEHASH\s*=\s*(0x[0-9a-fA-F]{64})\s*;", lib_src)
check(m_hash is not None and m_hash.group(1).lower() == runtime_codehash,
      f"evm/src/LeanSphincs.sol RUNTIME_CODEHASH does not match evm/bytecode/leansphincs.hex ({runtime_codehash})")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ bytecode and wrapper match asm/, and formal/ is current")
