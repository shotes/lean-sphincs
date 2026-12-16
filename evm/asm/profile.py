#!/usr/bin/env python3
"""The gas of one valid call of LeanSphincsAsm.bin, by section (LeanSphincsAsm.marks.json) and by opcode.

    <python with ethereum-execution> evm/asm/profile.py [vector label]"""

import bisect
import collections
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = sys.argv[:1] + ["0"] + sys.argv[1:]          # difftest's argv: tampered calls, then the bytecode
import difftest  # noqa: E402
import ethereum.trace as trace  # noqa: E402

label = sys.argv[2] if len(sys.argv) > 2 else "python_key0_0"
marks = json.load(open(os.path.join(HERE, "LeanSphincsAsm.marks.json")))
starts = [pc for pc, _ in marks]
by_section = collections.Counter()
by_op = collections.Counter()
count_op = collections.Counter()
pending = []


def tracer(evm, event, trace_memory=False, trace_stack=True, trace_return_data=False):
    if isinstance(event, trace.OpStart):
        pending.append((int(evm.pc), event.op.name, int(evm.gas_left), evm.message.depth))
    elif isinstance(event, (trace.OpEnd, trace.OpException)) and pending:
        pc, op, before, depth = pending.pop()
        cost = before - int(evm.gas_left)
        section = marks[bisect.bisect_right(starts, pc) - 1][1] if pc >= starts[0] else "entry"
        by_section[section] += cost
        by_op[op] += cost
        count_op[op] += 1


for vlabel, P, root, m0, m1, sig, ok in difftest.vectors():
    if vlabel == label:
        break
trace.set_evm_trace(tracer)
status, output, used, inputs = difftest.call(difftest.OPTIMIZED, difftest.encode(P, root, m0, m1, sig))
trace.set_evm_trace(trace.discard_evm_trace)
print(label, status, output.hex()[-2:], "gas", used, "hashes", len(inputs))
total = sum(by_section.values())
for section, g in sorted(by_section.items(), key=lambda x: -x[1]):
    print(f"  {section:28s} {g:7d}")
print("  total", total)
keccak = by_op["KECCAK256"]
print("opcodes:")
for op, g in by_op.most_common(30):
    print(f"  {op:16s} {g:7d}  x{count_op[op]}")
print("non-Keccak gas", total - keccak)
