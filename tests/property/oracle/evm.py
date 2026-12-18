"""The EVM verifier, run by the Python execution specs (EELS), and the signatures it is called with."""

#     selector                         The selector of `verify`.
#     call <calldata>                  Run the verifier: `<status> <output> <gas> <hash inputs>`.
#                                      The status is ok, revert or halt; the inputs of KECCAK256 are joined by `,`.
#     callvalue <calldata> <wei>       The same for a call that is not static and carries that value.
#     codecall <calldata> <word>       `<status> <output> <gas> <hashes>` of a call whose encoding hash of the
#                                      bottom layer gives that word.
#     sign <key> <m>                   `<pk> <sig>`: a signature that the Python verifier accepts.
#     rootbit <key> <m> <bit>          `<pk> <sig>`: signed as the key whose root differs in one bit, by that key.
#     resign <key> <m> <sig> <layer> <total> <skip> <counter only>
#                                      The signature with one layer signed again at another counter.
#     resignfrom <key> <m> <sig> <layer> <start>
#                                      The same at the first counter from `start` on whose digits sum to the target.
#     verify <pk> <m> <sig>            `<true|false> <hash inputs>` of `sphincs.verify`.
#     vector <i>, rejected <i>         A vector of evm/test/LeanSphincs.t.sol: `<label> <pk> <m> <sig> 0`.
#     counts                           How many vectors of each kind there are.
#     claims                           `<name>=<value>` for what the repository states of the verifier: the
#                                      selector and the gas range of the READMEs, the gas bound of the Foundry
#                                      test, the sizes of evm/README.md, of scripts/scheme.py and of the files, the
#                                      code hash of evm/src/LeanSphincs.sol and that of the runtime.
#     gasrange                         `<least> <most> <calls>`: the gas of the frames that returned true so far.
#     wholerange                       The same of the frames that ran every hash of a verification.
#     subcall <calldata> <subs>        `call`, with hashes of the run replaced: `<number>:<word>,...`, the number
#                                      of a KECCAK256 from 0 and the word it gives in the place of its own.
#     subverify <pk> <m> <sig> <subs>  `verify`, with the same hashes of `sphincs.verify` replaced.
#     callin <fork> <static> <gas> <calldata>
#                                      `<status> <output> <gas> <hashes>` of the call on that fork of the execution
#                                      specs, static (1) or not (0), its frame given that much gas.
#     opcodes                          The instructions of the runtime, each once.
#     tracing <0|1>                    From here on, keep (1) or not (0) what the calls of the verifier run.
#     coverage                         `<instructions> <run> <positions not run>` of the runtime, over the calls
#                                      made while tracing.
#     last                             `<bytes of memory> <depth of the stack>` that the last traced call reached.
#     wrapped <calldata>               `<status> <success> <gas> <return data>`: the verifier called through
#                                      oracle/asm/wrapper.eas in the execution specs; the gas is what the caller
#                                      spends around its STATICCALL, the verifier's account cold.
#     revm <calldata>                  The same in revm: an `eth_call` of an anvil of Foundry on this machine.
#     deploy <wei>                     `<status> <code> <gas>` of a creation transaction of the creation code in
#                                      revm, with that value.
#     create <wei>                     `<status> <output>`: the creation code of evm/bytecode run with that value;
#                                      the output is `runtime` when it is evm/bytecode/leansphincs.hex.
#
# Bytes are in hexadecimal, `-` for none.  A key is named as `signer.py` says.
#
# The bytecode is evm/bytecode/leansphincs.hex, which `make -C evm check` holds to evm/asm/main.eas.
# The fork is Prague, the `evm_version` of evm/foundry.toml.
#
# `LEANSPHINCS_VERIFIER_RUNTIME` names a file of another runtime bytecode with the same interface, to run in its
# place: the gas that the repository states is not its gas.

import dataclasses
import atexit
import importlib
import json
import socket
import subprocess
import time
import urllib.request
import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
import signer  # noqa: E402
from common import sphincs, tohex, unhex  # noqa: E402
from ethereum import trace  # noqa: E402
from ethereum_types.bytes import Bytes20, Bytes32  # noqa: E402
from ethereum_types.numeric import U64, U256, Uint  # noqa: E402

FORKS = {}


def modules(fork):
    """The modules of a fork of the execution specs: the interpreter, the state, the errors and KECCAK256."""
    if fork not in FORKS:
        base = "ethereum.forks." + fork
        FORKS[fork] = tuple(
            importlib.import_module(base + name)
            for name in (".vm", ".vm.interpreter", ".state", ".fork_types", ".vm.exceptions", ".vm.instructions.keccak")
        )
    return FORKS[fork]


# The fork of the calls that name none: the `evm_version` of evm/foundry.toml.
FORK = "prague"

CALLER = bytes.fromhex("ca" * 20)
TARGET = bytes.fromhex("c0de" * 10)
GAS = 30_000_000
N = sphincs.N



def read(*path):
    return open(os.path.join(common.ROOT, *path)).read()


RUNTIME = bytes.fromhex(read("evm", "bytecode", "leansphincs.hex"))
INITCODE = bytes.fromhex(read("evm", "bytecode", "leansphincs_initcode.hex"))
OTHER = os.environ.get("LEANSPHINCS_VERIFIER_RUNTIME")
CODE = open(OTHER, "rb").read() if OTHER else RUNTIME
SELECTOR = common.keccak256(b"verify(bytes,bytes,bytes)")[:4]
# The gas of the frames that returned true: least, most, how many.  And of those that ran every hash of a
# verification, with a hash replaced or without.
ACCEPTED_GAS = [None, None, 0]
WHOLE_GAS = [None, None, 0]


def build(cls, values):
    """An instance of a dataclass from the values it has fields for."""
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


def call(data, value=0, program=None, subs=None, fork=FORK, static=None, gas=GAS, others=None):
    """A call of the verifier with `data`: status, output, gas used by its frame, hash inputs.

    The call is static.  With `value` it is not, and carries that many wei; `static` says so whatever the value.
    With `subs`, a map from the number of a KECCAK256 of the run to a word, that hash gives that word in the place
    of its own.  With `program`, that code runs in the verifier's place.  The frame is given `gas`.  `others` are
    accounts that the program may call: a map from an address to its code.

    While `TRACING` is set and the verifier itself runs, the positions of the instructions it runs are kept, and
    the bytes of memory and the depth of the stack that the call reached."""
    vm, interpreter, state_module, fork_types, exceptions, keccak_instruction = modules(fork)
    program = CODE if program is None else program
    static = value == 0 if static is None else static
    state = state_module.State()
    if value:
        state_module.set_account(state, Bytes20(CALLER), fork_types.Account(Uint(0), U256(value), b""))
    state_module.set_account(state, Bytes20(TARGET), fork_types.Account(Uint(1), U256(0), program))
    for address, code in (others or {}).items():
        state_module.set_account(state, Bytes20(address), fork_types.Account(Uint(1), U256(0), code))
    block_env = build(
        vm.BlockEnvironment,
        {
            "chain_id": U64(1),
            "state": state,
            "block_gas_limit": Uint(GAS),
            "block_hashes": [],
            "coinbase": Bytes20(bytes(20)),
            "number": Uint(1000),
            "time": U256(1_700_000_000),
            "base_fee_per_gas": Uint(7),
            "prev_randao": Bytes32(b"\x11" * 32),
            "excess_blob_gas": U64(0),
            "parent_beacon_block_root": Bytes32(b"\x22" * 32),
        },
    )
    tx_env = build(
        vm.TransactionEnvironment,
        {
            "origin": Bytes20(CALLER),
            "gas_price": Uint(10),
            "gas": Uint(GAS),
            "access_list_addresses": set(),
            "access_list_storage_keys": set(),
            "transient_storage": getattr(state_module, "TransientStorage", dict)(),
            "blob_versioned_hashes": (),
            "authorizations": (),
            "index_in_block": Uint(0),
            "tx_hash": None,
            "traces": [],
        },
    )
    message = build(
        vm.Message,
        {
            "block_env": block_env,
            "tx_env": tx_env,
            "caller": Bytes20(CALLER),
            "target": Bytes20(TARGET),
            "current_target": Bytes20(TARGET),
            "gas": Uint(gas),
            "value": U256(value),
            "data": data,
            "code_address": Bytes20(TARGET),
            "code": program,
            "depth": Uint(0),
            "should_transfer_value": value > 0,
            "is_static": static,
            "accessed_addresses": {Bytes20(CALLER), Bytes20(TARGET)},
            "accessed_storage_keys": set(),
            "disable_precompiles": False,
            "parent_evm": None,
        },
    )
    inputs = []
    real = keccak_instruction.keccak256

    def logging(preimage):
        inputs.append(bytes(preimage))
        if subs and len(inputs) - 1 in subs:
            return subs[len(inputs) - 1]
        return real(preimage)

    keccak_instruction.keccak256 = logging
    tracing = TRACING and program is CODE
    depth = [0]

    def tracer(evm, event, *_):
        if isinstance(event, trace.OpStart):
            RUN.add(int(evm.pc))
            depth[0] = max(depth[0], len(evm.stack))

    if tracing:
        before = trace.set_evm_trace(tracer)
    try:
        evm = interpreter.process_message(message)
    finally:
        keccak_instruction.keccak256 = real
        if tracing:
            trace.set_evm_trace(before)
    if tracing:
        LAST[:] = [len(evm.memory), depth[0]]
    if evm.error is None:
        status = "ok"
    elif isinstance(evm.error, exceptions.Revert):
        status = "revert"
    else:
        status = "halt"
    used = gas - int(evm.gas_left)
    if program is CODE and fork == FORK and status == "ok":
        if not subs and bytes(evm.output) == (1).to_bytes(32, "big"):
            widen(ACCEPTED_GAS, used)
        if len(inputs) == common.scheme.VERIFY_CALLS:
            widen(WHOLE_GAS, used)
    return status, bytes(evm.output), used, inputs


# The positions of the instructions that the verifier ran while `TRACING` was set, and the memory and the stack
# of the last such call.
TRACING = False
RUN = set()
LAST = [0, 0]


def instruction_starts():
    """The positions of the instructions of the runtime, read from its first byte on."""
    starts, at = [], 0
    while at < len(RUNTIME):
        starts.append(at)
        byte = RUNTIME[at]
        at += 1 + (byte - 0x5F if 0x60 <= byte <= 0x7F else 0)
    return starts


# The verifier behind a caller, in the execution specs and in revm.

VERIFIER = bytes.fromhex("5e" * 20)
WRAPPER = bytes.fromhex(open(os.path.join(HERE, "asm", "wrapper.hex")).read())
ANVIL = []


def rpc(port, method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    request = urllib.request.Request(f"http://127.0.0.1:{port}", body, {"Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)


def anvil():
    """The port of an anvil of Foundry (revm) on this machine, started once, with the caller and the verifier in
    its state.  `LEANSPHINCS_ANVIL` names the program, or it is the `anvil` of the path."""
    if not ANVIL:
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", 0))
            port = probe.getsockname()[1]
        program = os.environ.get("LEANSPHINCS_ANVIL", "anvil")
        child = subprocess.Popen(
            [program, "--port", str(port), "--hardfork", FORK, "--gas-limit", str(GAS), "--silent"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        atexit.register(child.terminate)
        for _ in range(100):
            try:
                rpc(port, "eth_chainId", [])
                break
            except OSError:
                time.sleep(0.1)
        for address, code in ((TARGET, WRAPPER), (VERIFIER, CODE)):
            answer = rpc(port, "anvil_setCode", ["0x" + address.hex(), "0x" + code.hex()])
            assert "error" not in answer, answer
        ANVIL.append(port)
    return ANVIL[0]


def show_wrapped(status, output):
    """What the caller returned: `<status> <success> <gas around the call> <return data>`."""
    if status != "ok" or len(output) < 96:
        return f"{status}\t-\t0\t-"
    success, gas, size = (int.from_bytes(output[i : i + 32], "big") for i in (0, 32, 64))
    assert len(output) == 96 + size
    return f"{status}\t{success}\t{gas}\t{tohex(output[96:])}"


def wrapped_specs(data):
    status, output, _, _ = call(data, program=WRAPPER, static=False, others={VERIFIER: CODE})
    return show_wrapped(status, output)


def wrapped_revm(data):
    answer = rpc(
        anvil(),
        "eth_call",
        [{"from": "0x" + CALLER.hex(), "to": "0x" + TARGET.hex(), "data": "0x" + data.hex(), "gas": hex(GAS)}, "latest"],
    )
    if "error" in answer:
        return f"error {answer['error'].get('message', '')}".replace("\t", " ")
    return show_wrapped("ok", bytes.fromhex(answer["result"][2:]))


def deploy(value):
    """A creation transaction of the creation code in revm, with that value: `<status> <code> <gas>`.  The status
    is that of the receipt, the code `runtime` when the account made holds evm/bytecode/leansphincs.hex."""
    port = anvil()
    sender = rpc(port, "eth_accounts", [])["result"][0]
    sent = rpc(port, "eth_sendTransaction", [{"from": sender, "data": "0x" + INITCODE.hex(), "value": hex(value), "gas": hex(5_000_000)}])
    if "error" in sent:
        return f"error {sent['error'].get('message', '')}".replace("\t", " ")
    receipt = None
    for _ in range(100):
        receipt = rpc(port, "eth_getTransactionReceipt", [sent["result"]])["result"]
        if receipt is not None:
            break
        time.sleep(0.05)
    made = receipt.get("contractAddress")
    code = bytes.fromhex(rpc(port, "eth_getCode", [made, "latest"])["result"][2:]) if made else b""
    status = "ok" if int(receipt["status"], 16) == 1 else "revert"
    return f"{status}\t{'runtime' if code == RUNTIME else tohex(code)}\t{int(receipt['gasUsed'], 16)}"


def widen(span, used):
    least, most, count = span
    span[:] = [used if least is None else min(least, used), used if most is None else max(most, used), count + 1]


def read_subs(text):
    """`<number>:<word>,...`, or `-` for none: the hashes of a run that give a word in the place of their own."""
    if text == "-":
        return {}
    return {int(number): bytes.fromhex(word) for number, word in (pair.split(":") for pair in text.split(","))}


def python_verify(pk, m, sig, subs):
    """`sphincs.verify` with those hashes replaced: its answer and its Keccak-256 inputs."""
    inputs = []
    real = sphincs.keccak256

    def logging(data):
        inputs.append(bytes(data))
        if len(inputs) - 1 in subs:
            return subs[len(inputs) - 1]
        return real(data)

    sphincs.keccak256 = logging
    try:
        return sphincs.verify(pk, m, sig), inputs
    finally:
        sphincs.keccak256 = real


def opcodes():
    """The instructions of the runtime, read from its first byte on, each once; a byte that is none is `0x..`, and
    `truncated` says that the last PUSH runs past the end."""
    ops = importlib.import_module("ethereum.forks." + FORK + ".vm.instructions").Ops
    names = {op.value: op.name for op in ops}
    found, at = set(), 0
    while at < len(RUNTIME):
        byte = RUNTIME[at]
        found.add(names.get(byte, f"0x{byte:02x}"))
        at += 1 + (byte - 0x5F if 0x60 <= byte <= 0x7F else 0)
    if at != len(RUNTIME):
        found.add("truncated")
    return sorted(found)


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


# The vectors of the Foundry test.


def read_vectors():
    text = read("evm", "test", "LeanSphincs.t.sol")
    data = r'hex"(\w*)"'
    accepted = re.findall(rf'check\("(\w+)", {data}, {data},\s*{data}\)', text)
    # The first vector is a function of the test, which other tests read too.
    first = re.search(
        rf"function pythonKey0_0\(\).*?pk = {data};\s*message = {data};\s*sig = {data};.*?"
        r'check\("(\w+)", pk, message, sig\)',
        text,
        re.S,
    )
    accepted.append((first.group(4), *first.groups()[:3]))
    refused = re.findall(
        rf'refused\(abi\.encodeCall\(v\.verify, \({data}, {data},\s*{data}\)\), "(\w+): accepted"\)', text
    )
    accepted = sorted((label, *(bytes.fromhex(x) for x in rest), 0) for label, *rest in accepted)
    refused = [(label, *(bytes.fromhex(x) for x in rest), 0) for *rest, label in refused]
    return accepted, refused


ACCEPTED, REFUSED = read_vectors()


def show_vector(vector):
    label, pk, m, sig, gas = vector
    return "\t".join([label, tohex(pk), tohex(m), tohex(sig), str(gas)])


# What the repository states of the verifier, each beside what the files give.


def number(pattern, text):
    found = re.search(pattern, text)
    return found.group(1).replace(",", "").replace("_", "") if found else "none"


def claims():
    top, evm_readme = read("README.md"), read("evm", "README.md")
    test, library = read("evm", "test", "LeanSphincs.t.sol"), read("evm", "src", "LeanSphincs.sol")
    figures = {
        "selector": tohex(SELECTOR),
        "selector_readme": number(r"Selector: `0x([0-9a-f]{8})`", evm_readme),
        "gas_least": number(r"warm call, ([\d,]+)\u2013[\d,]+ measured", top),
        "gas_most": number(r"warm call, [\d,]+\u2013([\d,]+) measured", top),
        "gas_bound": number(r"require\(used <= ([\d_]+),", test),
        "hash_calls_readme": number(r"measured; ([\d,]+) Keccak-256 calls", top),
        "hash_calls": str(common.scheme.VERIFY_CALLS),
        "runtime_bytes_readme": number(r"Deployed runtime bytecode \(`([\d,]+)` bytes", evm_readme),
        "runtime_bytes": str(len(RUNTIME)),
        "initcode_bytes_readme": number(r"Creation bytecode \(`([\d,]+)` bytes", evm_readme),
        "initcode_bytes": str(len(INITCODE)),
        "constructor_bytes_readme": number(r"Minimal ([\d,]+)-byte non-payable constructor", evm_readme),
        "initcode_ends_with_runtime": str(int(INITCODE.endswith(RUNTIME))),
        "codehash_library": number(r"RUNTIME_CODEHASH\s*=\s*0x([0-9a-fA-F]{64})\s*;", library).lower(),
        "codehash": common.keccak256(RUNTIME).hex(),
        "calldata_scheme": str(common.scheme.CALLDATA),
        "calldata_readme": number(r"all-zero padding in bytes `[\d,]+\.\.([\d,]+)`", evm_readme),
        "unpadded_readme": number(r"Any `calldatasize >= ([\d,]+)`", evm_readme),
    }
    return "\t".join(f"{name}={value}" for name, value in figures.items())


def answer(words):
    match words:
        case ["selector"]:
            return tohex(SELECTOR)
        case ["call", data]:
            status, output, gas, inputs = call(unhex(data))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["callvalue", data, value]:
            status, output, gas, inputs = call(unhex(data), value=int(value))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["codecall", data, word]:
            status, output, gas, inputs = call(unhex(data), subs={sphincs.K * (sphincs.A + 1) + 2: unhex(word)})
            return "\t".join([status, tohex(output), str(gas), str(len(inputs))])
        case ["create", value]:
            status, output, _, _ = call(b"", value=int(value), program=INITCODE)
            return status + "\t" + ("runtime" if output == RUNTIME else tohex(output))
        case ["subcall", data, subs]:
            status, output, gas, inputs = call(unhex(data), subs=read_subs(subs))
            return "\t".join([status, tohex(output), str(gas), join(inputs)])
        case ["subverify", pk, m, sig, subs]:
            ok, inputs = python_verify(unhex(pk), unhex(m), unhex(sig), read_subs(subs))
            return ("true" if ok else "false") + "\t" + join(inputs)
        case ["callin", fork, static, gas, data]:
            status, output, used, inputs = call(unhex(data), fork=fork, static=static == "1", gas=int(gas))
            return "\t".join([status, tohex(output), str(used), str(len(inputs))])
        case ["tracing", on]:
            global TRACING
            TRACING = on == "1"
            return "ok"
        case ["coverage"]:
            starts = instruction_starts()
            missed = [at for at in starts if at not in RUN]
            return f"{len(starts)}\t{len(starts) - len(missed)}\t" + (",".join(map(str, missed)) or "-")
        case ["last"]:
            return f"{LAST[0]}\t{LAST[1]}"
        case ["wrapped", data]:
            return wrapped_specs(unhex(data))
        case ["revm", data]:
            return wrapped_revm(unhex(data))
        case ["deploy", value]:
            return deploy(int(value))
        case ["opcodes"]:
            return "\t".join(opcodes())
        case ["wholerange"]:
            least, most, count = WHOLE_GAS
            return f"{least or 0}\t{most or 0}\t{count}"
        case ["claims"]:
            return claims()
        case ["gasrange"]:
            least, most, count = ACCEPTED_GAS
            return f"{least or 0}\t{most or 0}\t{count}"
        case ["sign", name, m]:
            pk, _ = signer.key(name)
            sig = signer.sign(name, unhex(m))
            assert sphincs.verify(pk, unhex(m), sig)
            return tohex(pk) + "\t" + tohex(sig)
        case ["rootbit", name, m, bit]:
            pk, _ = signer.key(name)
            root = (int.from_bytes(pk[N:], "big") ^ (1 << int(bit))).to_bytes(N, "big")
            return tohex(pk[:N] + root) + "\t" + tohex(signer.sign(name, unhex(m), root))
        case ["resign", name, m, sig, layer, total, skip, counter_only]:
            return tohex(
                signer.resign(name, unhex(m), unhex(sig), int(layer), int(total), int(skip), counter_only == "1")
            )
        case ["resignfrom", name, m, sig, layer, start]:
            return tohex(signer.resign(name, unhex(m), unhex(sig), int(layer), sphincs.T, 0, False, int(start)))
        case ["verify", pk, m, sig]:
            ok, inputs = common.logged(lambda: sphincs.verify(unhex(pk), unhex(m), unhex(sig)))
            return ("true" if ok else "false") + "\t" + join(inputs)
        case ["vector", i]:
            return show_vector(ACCEPTED[int(i)])
        case ["rejected", i]:
            return show_vector(REFUSED[int(i)])
        case ["counts"]:
            return f"{len(ACCEPTED)}\t{len(REFUSED)}"
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
