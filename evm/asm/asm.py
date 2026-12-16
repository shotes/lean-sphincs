"""A small EVM assembler with a symbolic stack.

Each item of the stack has a name, so a DUP is asked for by name and its depth is computed. Labels are JUMPDESTs; a
PUSH of a label is a PUSH2, resolved in a second pass. `at(pc)` checks that the code is at that pc, so a fixed layout
(the chain ladder) is asserted, not assumed."""

OPS = {
    "STOP": 0x00, "ADD": 0x01, "MUL": 0x02, "SUB": 0x03, "DIV": 0x04, "MOD": 0x06,
    "LT": 0x10, "GT": 0x11, "SLT": 0x12, "SGT": 0x13, "EQ": 0x14, "ISZERO": 0x15,
    "AND": 0x16, "OR": 0x17, "XOR": 0x18, "NOT": 0x19, "BYTE": 0x1A, "SHL": 0x1B, "SHR": 0x1C, "SAR": 0x1D,
    "KECCAK256": 0x20, "ADDRESS": 0x30, "CALLVALUE": 0x34, "CALLDATALOAD": 0x35, "CALLDATASIZE": 0x36,
    "CALLDATACOPY": 0x37, "RETURNDATASIZE": 0x3D, "RETURNDATACOPY": 0x3E,
    "POP": 0x50, "MLOAD": 0x51, "MSTORE": 0x52, "MSTORE8": 0x53, "JUMP": 0x56, "JUMPI": 0x57, "PC": 0x58,
    "GAS": 0x5A, "JUMPDEST": 0x5B, "MCOPY": 0x5E, "PUSH0": 0x5F,
    "STATICCALL": 0xFA, "RETURN": 0xF3, "REVERT": 0xFD, "INVALID": 0xFE,
}
# (items popped, items pushed)
EFFECT = {
    "STOP": (0, 0), "ADD": (2, 1), "MUL": (2, 1), "SUB": (2, 1), "DIV": (2, 1), "MOD": (2, 1),
    "LT": (2, 1), "GT": (2, 1), "SLT": (2, 1), "SGT": (2, 1), "EQ": (2, 1), "ISZERO": (1, 1),
    "AND": (2, 1), "OR": (2, 1), "XOR": (2, 1), "NOT": (1, 1), "BYTE": (2, 1), "SHL": (2, 1), "SHR": (2, 1),
    "SAR": (2, 1), "KECCAK256": (2, 1), "ADDRESS": (0, 1), "CALLVALUE": (0, 1), "CALLDATALOAD": (1, 1),
    "CALLDATASIZE": (0, 1), "CALLDATACOPY": (3, 0), "RETURNDATASIZE": (0, 1), "RETURNDATACOPY": (3, 0),
    "POP": (1, 0), "MLOAD": (1, 1), "MSTORE": (2, 0), "MSTORE8": (2, 0), "JUMP": (1, 0), "JUMPI": (2, 0),
    "PC": (0, 1), "GAS": (0, 1), "JUMPDEST": (0, 0), "MCOPY": (3, 0), "STATICCALL": (6, 1), "RETURN": (2, 0),
    "REVERT": (2, 0), "INVALID": (0, 0),
}


class Asm:
    def __init__(self):
        self.items = []         # bytes, or ("label", name) as a PUSH2 placeholder
        self.labels = {}
        self.pc = 0
        self.stack = []         # names, the top last
        self.marks = []         # (pc, section), for the profile

    # ------------------------------------------------------------------ raw emission

    def _emit(self, data):
        self.items.append(bytes(data))
        self.pc += len(data)

    def op(self, name, result=None):
        """An opcode: pops its arguments (top first) and pushes `result` if it pushes."""
        pops, pushes = EFFECT[name]
        assert len(self.stack) >= pops, (name, self.stack)
        if pops:
            del self.stack[-pops:]
        if pushes:
            self.stack.append(result if result is not None else name.lower())
        self._emit([OPS[name]])

    def push(self, value, name=None, size=None):
        assert value >= 0
        if value == 0 and size is None:
            self._emit([OPS["PUSH0"]])
        else:
            n = size if size is not None else max(1, (value.bit_length() + 7) // 8)
            assert 1 <= n <= 32 and value < 1 << (8 * n), (value, n)
            self._emit([0x5F + n] + list(value.to_bytes(n, "big")))
        self.stack.append(name if name is not None else hex(value))

    def push_label(self, label, name=None):
        self.items.append(("label", label))
        self.pc += 3
        self.stack.append(name if name is not None else "@" + label)

    def label(self, name, stack=None):
        """A JUMPDEST. `stack`, when given, is the stack on arrival (after a jump)."""
        assert name not in self.labels, name
        self.labels[name] = self.pc
        self._emit([OPS["JUMPDEST"]])
        if stack is not None:
            self.stack = list(stack)

    def mark(self, section):
        self.marks.append((self.pc, section))

    def at(self, pc):
        assert self.pc == pc, (self.pc, pc)

    # ------------------------------------------------------------------ stack by name

    def depth(self, name):
        """1 for the top."""
        for i in range(len(self.stack) - 1, -1, -1):
            if self.stack[i] == name:
                return len(self.stack) - i
        raise KeyError((name, self.stack))

    def dup(self, name, as_=None):
        d = self.depth(name)
        assert d <= 16, (name, d, self.stack)
        self._emit([0x7F + d])
        self.stack.append(as_ if as_ is not None else name)

    def swap(self, n):
        assert 1 <= n <= 16 and len(self.stack) > n
        self._emit([0x8F + n])
        self.stack[-1], self.stack[-1 - n] = self.stack[-1 - n], self.stack[-1]

    def rename(self, name):
        self.stack[-1] = name

    def drop(self, name):
        """POP, if `name` is on top."""
        assert self.stack[-1] == name, (name, self.stack)
        self.op("POP")

    def bring(self, name):
        """SWAP `name` to the top."""
        d = self.depth(name)
        if d > 1:
            self.swap(d - 1)

    def discard(self, name):
        self.bring(name)
        self.op("POP")

    # ------------------------------------------------------------------ assembly

    def code(self):
        out = b""
        for item in self.items:
            if isinstance(item, tuple):
                out += bytes([0x61]) + self.labels[item[1]].to_bytes(2, "big")
            else:
                out += item
        assert len(out) == self.pc
        return out
