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
#     vector <i>, rejected <i>         A vector of evm/test/LeanSphincs.t.sol: `<label> <pk> <m> <sig> <gas>`.
#     counts                           How many vectors of each kind there are.
#     model <pk> <m> <sig>             The gas that evm/gas.json's model gives a signature whose sums are right.
#     bound                            `<recomputed> <recorded>`: the most the model gives, and evm/gas.json's.
#     gasjson                          `<figure>=<1|0>` for the other figures of evm/gas.json, 1 where it is the
#                                      scheme's or the vectors'; and `refused=<gas>`, a call refused at the digit
#                                      sum of the bottom layer.
#     digitsum <word>                  `<lanes> <plain>`: evm/gen.py's sum of 36 digits in lanes, and one by one.
#
# Bytes are in hexadecimal, `-` for none.  A key is named as `signer.py` says.
#
# The bytecode is the one `forge build` leaves in evm/out, built as evm/foundry.toml says.
# The fork is Cancun, the `evm_version` of evm/foundry.toml.
#
# `LEANSPHINCS_VERIFIER_RUNTIME` names a file of another runtime bytecode with the same interface, to run in its
# place: the gas of evm/gas.json is not its gas.

import dataclasses
import importlib
import json
import os
import re
import sys

# The interpreter runs isolated, so the directory of this file is not on the path.
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import signer  # noqa: E402
from common import sphincs, tohex, unhex  # noqa: E402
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
N = sphincs.N

ARTIFACT = os.path.join(common.ROOT, "evm", "out", "LeanSphincs.sol", "LeanSphincs.json")
OTHER = os.environ.get("LEANSPHINCS_VERIFIER_RUNTIME")
if OTHER:
    CODE = open(OTHER, "rb").read()
elif os.path.exists(ARTIFACT):
    CODE = bytes.fromhex(json.load(open(ARTIFACT))["deployedBytecode"]["object"][2:])
else:
    sys.exit("evm/out has no LeanSphincs.json: run `forge build` in evm/ first")
SELECTOR = common.keccak256(b"verify(bytes32,bytes32,bytes32,bytes32,bytes)")[:4]
GAS_JSON = json.load(open(os.path.join(common.ROOT, "evm", "gas.json")))


def build(cls, values):
    """An instance of a dataclass from the values it has fields for."""
    return cls(**{field.name: values[field.name] for field in dataclasses.fields(cls)})


def call(data, value=0, code=None):
    """A call of the verifier with `data`: status, output, gas used by its frame, hash inputs.

    The call is static.  With `value` it is not, and carries that many wei.  With `code`, the encoding hash of the
    bottom layer gives that word in the place of its own: the hash after the digest, the FORS trees and their
    roots."""
    state = state_module.State()
    if value:
        state_module.set_account(state, Bytes20(CALLER), fork_types.Account(Uint(0), U256(value), b""))
    state_module.set_account(state, Bytes20(TARGET), fork_types.Account(Uint(1), U256(0), CODE))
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
            "transient_storage": state_module.TransientStorage(),
            "blob_versioned_hashes": (),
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
            "gas": Uint(GAS),
            "value": U256(value),
            "data": data,
            "code_address": Bytes20(TARGET),
            "code": CODE,
            "depth": Uint(0),
            "should_transfer_value": value > 0,
            "is_static": value == 0,
            "accessed_addresses": {Bytes20(CALLER), Bytes20(TARGET)},
            "accessed_storage_keys": set(),
            "parent_evm": None,
        },
    )
    inputs = []
    real = keccak_instruction.keccak256

    def logging(preimage):
        inputs.append(bytes(preimage))
        if code is not None and len(inputs) == sphincs.K * (sphincs.A + 1) + 3:
            return code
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
        status = "halt"
    return status, bytes(evm.output), GAS - int(evm.gas_left), inputs


def join(inputs):
    return ",".join(data.hex() for data in inputs) or "-"


# The vectors of the Foundry test.


def read_vectors():
    text = open(os.path.join(common.ROOT, "evm", "test", "LeanSphincs.t.sol")).read()
    word = r"0x(\w{64})"
    accepted = re.findall(
        rf'check\("(\w+)", {word}, {word}, {word}, {word},\s*hex"(\w+)"\)', text
    )
    refused = re.findall(
        rf'refused\(abi\.encodeCall\(v\.verify, \({word}, {word}, {word}, {word},\s*hex"(\w+)"\)\), '
        rf'"(\w+): accepted"\)',
        text,
    )

    def triple(P, root, m0, m1, sig):
        P, root, m0, m1 = (bytes.fromhex(x) for x in (P, root, m0, m1))
        return P[:N] + root[:N], m0 + m1[: sphincs.MSG_LEN - 32], bytes.fromhex(sig)

    # Foundry runs the tests in the order of their names, and evm/gas.json lists the gas in that order.
    accepted = sorted((label, *triple(*rest)) for label, *rest in accepted)
    gas = GAS_JSON["execution_gas_of_each_vector"]
    assert len(gas) == len(accepted)
    accepted = [(*vector, g) for vector, g in zip(accepted, gas)]
    refused = [(label, *triple(*rest), 0) for *rest, label in refused]
    return accepted, refused


ACCEPTED, REFUSED = read_vectors()


def show_vector(vector):
    label, pk, m, sig, gas = vector
    return "\t".join([label, tohex(pk), tohex(m), tohex(sig), str(gas)])


# The gas model of evm/gas.json.


def model(pk, m, sig):
    """base + the cost of each digit, as `fit_gas_bound` of evm/gen.py fitted them."""
    fitted = GAS_JSON["execution_gas_model"]
    counts = signer.digit_counts(pk, m, sig)
    return fitted["base"] + sum(cost * count for cost, count in zip(fitted["digit_costs"], counts))


def bound(pick=max):
    """The most the model gives, or the least: per layer, the best 36 digits of sum 340, found over every sum."""
    fitted = GAS_JSON["execution_gas_model"]
    cost = fitted["digit_costs"]
    best = {0: 0}
    for _ in range(sphincs.V):
        following = {}
        for total, value in best.items():
            for digit in range(sphincs.W):
                if total + digit <= sphincs.T:
                    candidate = value + cost[digit]
                    following[total + digit] = pick(candidate, following.get(total + digit, candidate))
        best = following
    return fitted["base"] + 3 * best[sphincs.T]


def gas_figures():
    """The figures of evm/gas.json that are not a gas of the verifier, and the order of those that are.

    The parameters and the sizes are those of sphincs.py and of scripts/scheme.py.  The zero bytes are counted
    again in the call data of each accepted vector.  The sample of 1,000 signatures lies within what the model
    gives, and a call refused at a digit sum costs more at each layer, and no more than the bound."""
    calls = [
        SELECTOR
        + pk[:N].ljust(32, b"\0")
        + pk[N:].ljust(32, b"\0")
        + m[:32]
        + m[32:].ljust(32, b"\0")
        + (0xA0).to_bytes(32, "big")
        + len(sig).to_bytes(32, "big")
        + sig
        + bytes(-len(sig) % 32)
        for _, pk, m, sig, _ in ACCEPTED
    ]
    sample = GAS_JSON["execution_gas_sample"]
    refused = GAS_JSON["execution_gas_of_invalid_digit_sums"]["of_each_layer"]
    figures = {
        "n, layers, fors, wots": [GAS_JSON[name] for name in ("n", "layers", "fors", "wots")]
        == [N, list(sphincs.LAYERS[::-1]), [sphincs.K, sphincs.A], [sphincs.V, sphincs.W, sphincs.T]],
        "signature_bytes": GAS_JSON["signature_bytes"] == sphincs.SIG == common.scheme.SIZE,
        "calldata_bytes": {len(data) for data in calls} == {GAS_JSON["calldata_bytes"]} == {common.scheme.CALLDATA},
        "hash_calls": GAS_JSON["hash_calls"] == common.scheme.VERIFY_CALLS,
        "calldata_zero_bytes_of_each_vector": GAS_JSON["calldata_zero_bytes_of_each_vector"]
        == [data.count(0) for data in calls],
        "execution_gas_sample": bound(min) <= sample["least"] <= sample["mean"] <= sample["largest"] <= bound(),
        "execution_gas_of_invalid_digit_sums": len(refused) == 3
        and refused[0] < refused[1] < refused[2] <= GAS_JSON["execution_gas"],
    }
    return "\t".join([f"{name}={int(ok)}" for name, ok in figures.items()] + [f"refused={refused[0]}"])


def digit_sum(word):
    """evm/gen.py's sum in lanes, and the sum digit by digit."""
    import gen  # It replaces the hashes of sphincs.py by its own: put ours back.

    sphincs.keccak256 = common.keccak256
    sphincs.shake256 = common.shake256
    _, _, lanes = gen.digit_sum4()
    plain = sum((word >> (252 - 4 * i)) & 15 for i in range(sphincs.V))
    return lanes(word), plain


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
            status, output, gas, inputs = call(unhex(data), code=unhex(word))
            return "\t".join([status, tohex(output), str(gas), str(len(inputs))])
        case ["gasjson"]:
            return gas_figures()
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
        case ["model", pk, m, sig]:
            return str(model(unhex(pk), unhex(m), unhex(sig)))
        case ["bound"]:
            return f"{bound()}\t{GAS_JSON['execution_gas']}"
        case ["digitsum", word]:
            lanes, plain = digit_sum(int.from_bytes(unhex(word), "big"))
            return f"{lanes}\t{plain}"
    return "error unknown command"


if __name__ == "__main__":
    common.serve(answer)
