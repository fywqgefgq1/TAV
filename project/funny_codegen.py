from __future__ import annotations

import struct
from typing import Dict, List, Tuple

import funny_ir_opt as ir

ARRAY_CLASS = "ImmutableIntArray"
ARRAY_DESC = f"L{ARRAY_CLASS};"
CLASS_VERSION = 49

OPCODES = {
    "iconst_m1": 0x02, "iconst_0": 0x03, "iconst_1": 0x04, "iconst_2": 0x05, "iconst_3": 0x06,
    "iconst_4": 0x07, "iconst_5": 0x08, "bipush": 0x10, "sipush": 0x11, "ldc": 0x12, "ldc_w": 0x13,
    "iload": 0x15, "aload": 0x19, "iaload": 0x2E, "aaload": 0x32, "istore": 0x36, "astore": 0x3A,
    "iastore": 0x4F, "aastore": 0x53, "dup": 0x59, "iadd": 0x60, "isub": 0x64, "imul": 0x68,
    "idiv": 0x6C, "ineg": 0x74, "if_icmpeq": 0x9F, "if_icmpne": 0xA0, "if_icmplt": 0xA1,
    "if_icmpge": 0xA2, "if_icmpgt": 0xA3, "if_icmple": 0xA4, "goto": 0xA7, "ireturn": 0xAC,
    "areturn": 0xB0, "invokevirtual": 0xB6, "invokespecial": 0xB7, "invokestatic": 0xB8,
    "new": 0xBB, "newarray": 0xBC, "anewarray": 0xBD, "athrow": 0xBF, "checkcast": 0xC0,
}
SHORT_LOCAL = {"iload": 0x1A, "aload": 0x2A, "istore": 0x3B, "astore": 0x4B}
BRANCHES = {"goto", "if_icmpeq", "if_icmpne", "if_icmplt", "if_icmpge", "if_icmpgt", "if_icmple"}
COMPARE = {"==": "if_icmpeq", "!=": "if_icmpne", "<": "if_icmplt",
           ">=": "if_icmpge", ">": "if_icmpgt", "<=": "if_icmple"}
ARITH = {"+": "iadd", "-": "isub", "*": "imul", "/": "idiv"}


class CodegenError(Exception):
    pass


def type_desc(t: str) -> str:
    return "I" if t == ir.INT else ARRAY_DESC


def return_kind(returns: List[Tuple[str, str]]) -> str:
    if len(returns) == 1:
        return "single"
    return "ints" if all(t == ir.INT for _, t in returns) else "objects"


def method_desc(fn: ir.IRFunction) -> str:
    args = "".join(type_desc(t) for _, t in fn.params)
    kind = return_kind(fn.returns)
    ret = (type_desc(fn.returns[0][1]) if kind == "single"
           else "[I" if kind == "ints" else "[Ljava/lang/Object;")
    return f"({args}){ret}"


class ConstantPool:
    def __init__(self):
        self.entries: List[bytes] = []
        self.index: Dict[bytes, int] = {}

    def _add(self, raw: bytes) -> int:
        if raw not in self.index:
            self.entries.append(raw)
            self.index[raw] = len(self.entries)
            if len(self.entries) >= 0xFFFF:
                raise CodegenError("constant pool overflow")
        return self.index[raw]

    def utf8(self, s: str) -> int:
        data = s.encode("utf-8").replace(b"\x00", b"\xc0\x80")
        return self._add(struct.pack(">BH", 1, len(data)) + data)

    def integer(self, v: int) -> int:
        return self._add(struct.pack(">Bi", 3, v))

    def cls(self, name: str) -> int:
        return self._add(struct.pack(">BH", 7, self.utf8(name)))

    def string(self, s: str) -> int:
        return self._add(struct.pack(">BH", 8, self.utf8(s)))

    def method(self, owner: str, name: str, desc: str) -> int:
        nat = self._add(struct.pack(">BHH", 12, self.utf8(name), self.utf8(desc)))
        return self._add(struct.pack(">BHH", 10, self.cls(owner), nat))


class MethodBuilder:
    def __init__(self, fn: ir.IRFunction, class_name: str, signatures: Dict[str, ir.IRFunction]):
        self.fn, self.class_name, self.signatures = fn, class_name, signatures
        self.code: List[tuple] = []
        self.slots: Dict[str, int] = {}
        for name, _ in fn.params:
            self.slots[name] = len(self.slots)
        for name in fn.vars:
            self.slots.setdefault(name, len(self.slots))
        self.scratch = len(self.slots)
        self.max_locals = self.scratch + 1
        self.max_stack = 8

    def emit(self, op: str, arg=None) -> None:
        self.code.append((op, arg))

    def is_array(self, name: str) -> bool:
        return self.fn.vars[name] == ir.ARRAY

    def push_int(self, v: int) -> None:
        if -1 <= v <= 5:
            self.emit("iconst_m1" if v == -1 else f"iconst_{v}")
        elif -128 <= v <= 127:
            self.emit("bipush", v)
        elif -32768 <= v <= 32767:
            self.emit("sipush", v)
        else:
            self.emit("ldc", ("int", v))

    def load(self, o: ir.Operand) -> None:
        if isinstance(o, ir.Const):
            self.push_int(o.value)
        else:
            self.emit("aload" if self.is_array(o.name) else "iload", self.slots[o.name])

    def store(self, name: str) -> None:
        self.emit("astore" if self.is_array(name) else "istore", self.slots[name])

    def build(self) -> List[tuple]:
        blocks = self.fn.cfg.blocks
        for k, block in enumerate(blocks):
            self.emit("label", block.label)
            following = blocks[k + 1].label if k + 1 < len(blocks) else None
            for ins in block.instrs:
                self.instr(ins, following)
        return self.code

    def instr(self, i: ir.Instr, following) -> None:
        op = i.op
        if op == "mov":
            self.load(i.args[0])
            self.store(i.dsts[0])
        elif op == "bin":
            self.load(i.args[0])
            self.load(i.args[1])
            self.emit(ARITH[i.sub])
            self.store(i.dsts[0])
        elif op == "neg":
            self.load(i.args[0])
            self.emit("ineg")
            self.store(i.dsts[0])
        elif op == "aempty":
            self.push_int(0)
            self.emit("newarray", "int")
            self.emit("invokestatic", (ARRAY_CLASS, "of", f"([I){ARRAY_DESC}"))
            self.store(i.dsts[0])
        elif op == "aload":
            self.load(i.args[0])
            self.load(i.args[1])
            self.emit("invokevirtual", (ARRAY_CLASS, "get", "(I)I"))
            self.store(i.dsts[0])
        elif op == "awith":
            for a in i.args:
                self.load(a)
            self.emit("invokevirtual", (ARRAY_CLASS, "with", f"(II){ARRAY_DESC}"))
            self.store(i.dsts[0])
        elif op == "alen":
            self.load(i.args[0])
            self.emit("invokevirtual", (ARRAY_CLASS, "length", "()I"))
            self.store(i.dsts[0])
        elif op == "call":
            self.call(i)
        elif op == "trap":
            self.emit("new", "java/lang/AssertionError")
            self.emit("dup")
            self.emit("ldc", ("string", i.sub))
            self.emit("invokespecial", ("java/lang/AssertionError", "<init>", "(Ljava/lang/Object;)V"))
            self.emit("athrow")
        elif op == "jmp":
            if i.targets[0] != following:
                self.emit("goto", i.targets[0])
        elif op == "cbr":
            self.load(i.args[0])
            self.load(i.args[1])
            self.emit(COMPARE[i.sub], i.targets[0])
            if i.targets[1] != following:
                self.emit("goto", i.targets[1])
        elif op == "ret":
            self.ret(i)
        else:
            raise CodegenError(f"cannot generate code for IR instruction '{op}'")

    def call(self, i: ir.Instr) -> None:
        callee = self.signatures[i.sub]
        for a in i.args:
            self.load(a)
        self.max_stack = max(self.max_stack, len(i.args) + 4)
        self.emit("invokestatic", (self.class_name, callee.name, method_desc(callee)))
        kind = return_kind(callee.returns)
        if kind == "single":
            self.store(i.dsts[0])
            return
        self.emit("astore", self.scratch)
        for k, (dst, (_, t)) in enumerate(zip(i.dsts, callee.returns)):
            self.emit("aload", self.scratch)
            self.push_int(k)
            if kind == "ints":
                self.emit("iaload")
            else:
                self.emit("aaload")
                if t == ir.INT:
                    self.emit("checkcast", "java/lang/Integer")
                    self.emit("invokevirtual", ("java/lang/Integer", "intValue", "()I"))
                else:
                    self.emit("checkcast", ARRAY_CLASS)
            self.store(dst)

    def ret(self, i: ir.Instr) -> None:
        kind = return_kind(self.fn.returns)
        if kind == "single":
            self.load(i.args[0])
            self.emit("areturn" if self.fn.returns[0][1] == ir.ARRAY else "ireturn")
            return
        self.push_int(len(i.args))
        if kind == "ints":
            self.emit("newarray", "int")
        else:
            self.emit("anewarray", "java/lang/Object")
        for k, (value, (_, t)) in enumerate(zip(i.args, self.fn.returns)):
            self.emit("dup")
            self.push_int(k)
            self.load(value)
            if kind == "ints":
                self.emit("iastore")
            else:
                if t == ir.INT:
                    self.emit("invokestatic", ("java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;"))
                self.emit("aastore")
        self.emit("areturn")


def _encode(op: str, arg, pool: ConstantPool) -> bytes:
    if op in SHORT_LOCAL:
        if arg <= 3:
            return bytes([SHORT_LOCAL[op] + arg])
        if arg <= 255:
            return bytes([OPCODES[op], arg])
        return struct.pack(">BBH", 0xC4, OPCODES[op], arg)
    code = OPCODES[op]
    if op == "bipush":
        return struct.pack(">Bb", code, arg)
    if op == "sipush":
        return struct.pack(">Bh", code, arg)
    if op == "ldc":
        kind, value = arg
        idx = pool.integer(value) if kind == "int" else pool.string(value)
        return bytes([code, idx]) if idx <= 255 else struct.pack(">BH", OPCODES["ldc_w"], idx)
    if op.startswith("invoke"):
        return struct.pack(">BH", code, pool.method(*arg))
    if op in ("new", "anewarray", "checkcast"):
        return struct.pack(">BH", code, pool.cls(arg))
    if op == "newarray":
        return bytes([code, 10])
    return bytes([code])


def assemble(code: List[tuple], pool: ConstantPool) -> bytes:
    chunks, labels, pc = [], {}, 0
    for op, arg in code:
        if op == "label":
            labels[arg] = pc
            continue
        size_or_bytes = 3 if op in BRANCHES else _encode(op, arg, pool)
        chunks.append((pc, op, arg, size_or_bytes))
        pc += 3 if op in BRANCHES else len(size_or_bytes)
    if pc > 0xFFFF:
        raise CodegenError("method body exceeds the JVM limit of 65535 bytes")
    out = bytearray()
    for at, op, arg, enc in chunks:
        if op in BRANCHES:
            offset = labels[arg] - at
            if not -32768 <= offset <= 32767:
                raise CodegenError("jump is too long for a 16-bit offset; split the function")
            out += struct.pack(">Bh", OPCODES[op], offset)
        else:
            out += enc
    return bytes(out)


def build_methods(program: ir.IRProgram, class_name: str) -> List[MethodBuilder]:
    signatures = {f.name: f for f in program.functions}
    methods = [MethodBuilder(f, class_name, signatures) for f in program.functions]
    for m in methods:
        if sum(1 for _ in m.fn.params) > 255:
            raise CodegenError(f"function '{m.fn.name}' has more than 255 parameters")
        m.build()
    return methods


def generate_class(program: ir.IRProgram, class_name: str) -> bytes:
    pool = ConstantPool()
    this_idx, super_idx = pool.cls(class_name), pool.cls("java/lang/Object")
    bodies = []
    for m in build_methods(program, class_name):
        body = assemble(m.code, pool)
        attr = struct.pack(">HHI", m.max_stack, m.max_locals, len(body)) + body + struct.pack(">HH", 0, 0)
        bodies.append(struct.pack(">HHHH", 0x0009, pool.utf8(m.fn.name),
                                  pool.utf8(method_desc(m.fn)), 1)
                      + struct.pack(">HI", pool.utf8("Code"), len(attr)) + attr)
    out = struct.pack(">IHHH", 0xCAFEBABE, 0, CLASS_VERSION, len(pool.entries) + 1)
    out += b"".join(pool.entries)
    out += struct.pack(">HHHHH", 0x0031, this_idx, super_idx, 0, 0)
    out += struct.pack(">H", len(bodies)) + b"".join(bodies)
    return out + struct.pack(">H", 0)


def jasmin_listing(program: ir.IRProgram, class_name: str) -> str:
    lines = [".bytecode 49.0", f".class public final {class_name}", ".super java/lang/Object"]
    for m in build_methods(program, class_name):
        lines += ["", f".method public static {m.fn.name}{method_desc(m.fn)}",
                  f"  .limit stack {m.max_stack}", f"  .limit locals {m.max_locals}"]
        lines += [f"  ; slot {s} = {n}: {m.fn.vars[n]}" for n, s in m.slots.items()]
        for op, arg in m.code:
            if op == "label":
                lines.append(f"L_{arg}:")
            elif op in BRANCHES:
                lines.append(f"  {op} L_{arg}")
            elif op == "ldc":
                lines.append(f"  ldc {arg[1]}" if arg[0] == "int" else f'  ldc "{arg[1]}"')
            elif op.startswith("invoke"):
                owner, name, desc = arg
                lines.append(f"  {op} {owner}/{name}{desc}")
            else:
                lines.append(f"  {op}" + ("" if arg is None else f" {arg}"))
        lines.append(".end method")
    return "\n".join(lines) + "\n"
