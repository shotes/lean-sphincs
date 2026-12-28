#!/usr/bin/env python3
"""Checks that the repository is consistent. Exits 1 and lists what differs.

    python3 scripts/check.py            (needs Go or GEAS for `make -C evm check`, no pip deps)
    python3 scripts/check.py --write    writes formal/StatementsCheck.lean

Checks:
- formal/StatementsCheck.lean matches scripts/scheme.py;
- formal/comparator.json matches the headline theorems in formal/AxiomsCheck.lean and formal/Challenge.lean;
- formal/lakefile.toml and formal/**/*.lean do not enable debug.skipKernelTC;
- formal/leanSphincs.lean imports every module under Model/, Scheme/, Statements/, and Proof/ (and formal/AxiomsCheck.lean imports leanSphincs);
- evm/sphincs.py, evm/asm/main.eas, and evm/src/LeanSphincs.sol parameters match scripts/scheme.py;
- evm/sphincs.py accepts every check(...) vector of evm/test/LeanSphincs.t.sol and refuses every refused(...) one;
- the test_lean_* vectors of evm/test/LeanSphincs.t.sol are those of formal/Tests/Spec.lean;
- the parameter table of README.md matches scripts/scheme.py (all rows but the measured EVM execution gas);
- `make -C evm check` passes (geas formatting, zero stack-comment warnings, bytecode/*.hex match asm/*.eas);
- evm/src/LeanSphincs.sol (RUNTIME_CODEHASH) matches evm/bytecode/leansphincs.hex.

Does not run `lake build` or `forge test`.
"""

import json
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

# ---------------------------------------------------------------- formal/comparator.json & Challenge.lean

comp_cfg = json.loads(read("formal", "comparator.json"))
comp_theorems = comp_cfg.get("theorem_names", [])
axioms_src = read("formal", "AxiomsCheck.lean")
headline_theorems = re.findall(r"^#print axioms (leanSphincs\.[A-Za-z0-9_]+)\s*$", axioms_src, re.M)
check(comp_theorems == headline_theorems,
      f"formal/comparator.json theorem_names ({comp_theorems}) do not match headline theorems in formal/AxiomsCheck.lean ({headline_theorems})")
challenge_src = read("formal", "Challenge.lean")
for thm in comp_theorems:
    short = thm.removeprefix("leanSphincs.")
    check(re.search(rf"^theorem\s+{re.escape(short)}\b", challenge_src, re.M) is not None,
          f"formal/Challenge.lean is missing `theorem {short}` from formal/comparator.json")

# Check that debug.skipKernelTC is not enabled in formal/lakefile.toml or any Lean source file.
check("skipKernelTC" not in read("formal", "lakefile.toml"),
      "formal/lakefile.toml mentions skipKernelTC")
for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, "formal")):
    dirnames[:] = [d for d in dirnames if d != ".lake"]
    for fn in filenames:
        if not fn.endswith(".lean"):
            continue
        rel = os.path.relpath(os.path.join(dirpath, fn), ROOT)
        src = open(os.path.join(dirpath, fn)).read()
        if rel in ("formal/StatementsCheck.lean", "formal/leanSphincs.lean"):
            check(re.search(r"set_option\s+debug\.skipKernelTC\b", src) is None,
                  f"{rel} sets debug.skipKernelTC")
        else:
            check("skipKernelTC" not in src, f"{rel} mentions skipKernelTC")

# ---------------------------------------------------------------- formal/ import coverage (for AxiomsCheck)


def strip_lean_comments(text):
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


FORMAL = os.path.join(ROOT, "formal")
MODULE_ROOTS = ("Model", "Scheme", "Statements", "Proof")
source_modules = set()
for mod_root in MODULE_ROOTS:
    for dirpath, _, filenames in os.walk(os.path.join(FORMAL, mod_root)):
        for fn in filenames:
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dirpath, fn), FORMAL)
                source_modules.add(rel[:-len(".lean")].replace(os.sep, "."))

root_imports = set()
for line in strip_lean_comments(read("formal", "leanSphincs.lean")).splitlines():
    m = re.match(r"^\s*public\s+(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$", line)
    if m and m.group(1).split(".", 1)[0] in MODULE_ROOTS:
        root_imports.add(m.group(1))

missing_modules = sorted(source_modules - root_imports)
extra_modules = sorted(root_imports - source_modules)
check(not missing_modules,
      "formal/leanSphincs.lean is missing imports (invisible to AxiomsCheck): " + ", ".join(missing_modules))
check(not extra_modules,
      "formal/leanSphincs.lean imports nonexistent modules: " + ", ".join(extra_modules))

axioms_imports = {
    m.group(1)
    for line in strip_lean_comments(read("formal", "AxiomsCheck.lean")).splitlines()
    if (m := re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$", line))
}
check("leanSphincs" in axioms_imports, "formal/AxiomsCheck.lean does not import leanSphincs")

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

# Every other vector of the Foundry test: sphincs.verify accepts those of check(...) and refuses those of refused(...).
vectors = {}
for m in re.finditer(r"^    function (test_\w+)\(\)[^{]*\{\n(.*?)\n    \}$", test_src, re.M | re.S):
    name, body = m.groups()
    parts = [bytes.fromhex(h) for h in re.findall(r'hex"([0-9a-fA-F]*)"', body)]
    if len(parts) == 3 and re.match(r"\s*(check|refused)\(", body):
        vectors[name] = (*parts, body.lstrip().startswith("check("))
check(len(vectors) >= 39, f"found only {len(vectors)} vectors in evm/test/LeanSphincs.t.sol")
for name, (pk, msg, sig, accepted) in vectors.items():
    check(sphincs.verify(pk, msg, sig) == accepted,
          f"evm/sphincs.py {'rejected' if accepted else 'accepted'} {name}() of evm/test/LeanSphincs.t.sol")

# The vectors of formal/Tests/Spec.lean, on which Spec.verify is evaluated, are those of the test_lean_* tests.
lean_src = read("formal", "Tests", "Spec.lean")


def lean_bytes(name):
    m = re.search(rf'^def {name} : Bytes := hex (\(.*?\)|"[0-9a-f]*")$', lean_src, re.M | re.S)
    check(m is not None, f"could not locate `def {name}` in formal/Tests/Spec.lean")
    return bytes.fromhex("".join(re.findall(r'"([0-9a-f]*)"', m.group(1)))) if m else b""


m_msg = re.search(r"^def message : Bytes := \(ramp (\d+)\)\.map \(· \+ 0x([0-9a-f]+)\)$", lean_src, re.M)
check(m_msg is not None, "could not locate `def message` in formal/Tests/Spec.lean")
if m_msg is not None:
    lean_msg = bytes((i + int(m_msg.group(2), 16)) % 256 for i in range(int(m_msg.group(1))))
    high = lean_bytes("highSignature")
    layer1 = sphincs.N + sphincs.K * (sphincs.A + 1) * sphincs.N + 4 + sphincs.V * sphincs.N + sphincs.LAYERS[0] * sphincs.N
    sum376 = high[:layer1] + lean_bytes("sum376Wots") + high[layer1 + 4 + sphincs.V * sphincs.N:]   # as sum376Signature
    for name, want in [
        ("test_lean_signature", (lean_bytes("publicKey"), lean_msg, lean_bytes("signature"), True)),
        ("test_lean_high_signature", (lean_bytes("highPublicKey"), lean_msg, high, True)),
        ("test_lean_sum376", (lean_bytes("highPublicKey"), lean_msg, sum376, False)),
        ("test_lean_root_bit", (lean_bytes("rootBitPublicKey"), lean_msg, lean_bytes("rootBitSignature"), False)),
    ]:
        check(vectors.get(name) == want, f"evm/test/LeanSphincs.t.sol {name}() differs from formal/Tests/Spec.lean")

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

# ---------------------------------------------------------------- README.md parameter table

readme = read("README.md")
for prop, want in [
    ("Construction", f"FORS `k={S.FORS_TREES}, a={S.FORS_HEIGHT}` · hypertree `h={'+'.join(map(str, S.LAYERS))}` · "
                     f"WOTS+C `v={S.CHAINS}, w={S.CHAIN_LENGTH}, T={S.TARGET_SUM}`"),
    ("Signing limits", f"{S.LIMITS[S.STANDARD]:,} (standard) / {S.LIMITS[S.AUTOMATED]:,} (automated) signing requests per key"),
    ("Signature", f"{S.SIZE:,} B"),
    ("Keys", f"{2 * S.N} B public key, {S.SEED} B secret seed"),
    ("Message", f"{S.MESSAGE} B"),
    # EIP-2780's base cost of 15,000 gas plus EIP-7976's floor of 64 gas per byte of calldata
    ("EVM calldata", f"{15_000 + 64 * S.CALLDATA:,} gas floor (after Glamsterdam; absorbs execution)"),
]:
    m = re.search(rf"^\| {re.escape(prop)} +\| (.*?) *\|$", readme, re.M)
    check(m is not None and m.group(1) == want, f"README.md parameter table: {prop} does not read `{want}`")

if errors:
    print("\n".join("DIFFERS: " + e for e in errors))
    sys.exit(1)
print("ok: evm/ bytecode and wrapper match asm/, formal/StatementsCheck.lean matches scripts/scheme.py, and formal/leanSphincs.lean imports every project module")
