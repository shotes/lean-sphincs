#!/usr/bin/env python3
"""Fresh signatures, made as `gen.py --measure` makes its sample: each call runs on both verifiers (difftest), which
must agree on status, output and Keccak inputs; prints the gas of each.

    <python with ethereum-execution and pycryptodome> evm/asm/sampletest.py [keys] [signatures per key]"""

import multiprocessing
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
keys = int(sys.argv[1]) if len(sys.argv) > 1 else 4
per = int(sys.argv[2]) if len(sys.argv) > 2 else 25
sys.argv = sys.argv[:1] + ["0"]
sys.path.insert(0, os.path.dirname(HERE))
import difftest  # noqa: E402
import gen  # noqa: E402

CALL = 4 + 6 * 32 + gen.sphincs.SIG + (-gen.sphincs.SIG % 32)


def job(args):
    k, per = args
    seed = gen.H(b"asm sample" + bytes([k]))
    data, _ = gen.sample_calls((seed, 0, per))
    invalid = gen.invalid_calls(seed) if k < 2 else b""
    return data, invalid


def main():
    with multiprocessing.Pool(min(keys, 6)) as pool:
        results = pool.map(job, [(k, per) for k in range(keys)])
    gas0, gas1, bad = [], [], 0
    for data, invalid in results:
        for i in range(0, len(data), CALL):
            a, b = difftest.compare("sample", data[i:i + CALL], expect=True)
            gas0.append(a[2])
            gas1.append(b[2])
        for i in range(0, len(invalid), CALL):
            a, b = difftest.compare("invalid digit sum, layer %d" % (i // CALL), invalid[i:i + CALL], expect=False)
            print("refused at the digit sum of layer %d: original %d, optimized %d" % (i // CALL, a[2], b[2]))
    print("signatures", len(gas0))
    for name, g in (("original", gas0), ("optimized", gas1)):
        print(f"{name:10s} least {min(g)} mean {statistics.mean(g):.0f} largest {max(g)}")
    print("FAILURES:", difftest.failures)
    sys.exit(1 if difftest.failures else 0)


if __name__ == "__main__":
    main()
