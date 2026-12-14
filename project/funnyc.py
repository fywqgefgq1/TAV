#!/usr/bin/env python3
"""funnyc: compiler of the Funny language to JVM byte code.

    funnyc.py build prog.funny -o build          -> build/Prog.class
    funnyc.py run   prog.funny func 5 [1,2,3]    -> compile, then execute on the JVM
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from typing import List

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import funny_codegen as cg
import funny_ir_opt as ir
import funny_typization as ft

RUNTIME_JAR = os.path.join(HERE, "runtime", "funny-runtime.jar")
RUNNER_SOURCE = os.path.join(HERE, "runtime", "FunnyRunner.java")


class CompileError(Exception):
    def __init__(self, messages: List[str]):
        super().__init__("\n".join(messages))
        self.messages = messages


@dataclass
class Options:
    runtime_asserts: bool = False
    runtime_contracts: bool = False
    passes: tuple = ir.PASS_NAMES
    infer_locals: bool = True


@dataclass
class Module:
    class_name: str
    bytecode: bytes
    ir: ir.IRProgram
    warnings: List[str] = field(default_factory=list)


def class_name_for(path: str) -> str:
    stem = os.path.splitext(os.path.basename(path))[0]
    name = re.sub(r"[^A-Za-z0-9_]", "_", stem) or "Module"
    name = name[0].upper() + name[1:]
    if not name[0].isalpha():
        name = "M" + name
    if name in (cg.ARRAY_CLASS, "FunnyRunner"):
        name += "Module"
    return name


def front_end(text: str, infer_locals: bool = True):
    program, diags = ft.analyze(text, infer_locals=infer_locals)
    if diags:
        raise CompileError([ft.format_diag(d, text) for d in diags])
    return program


def compile_source(text: str, class_name: str, options: Options | None = None) -> Module:
    options = options or Options()
    program = front_end(text, options.infer_locals)
    gen = ir.GenOptions(assertions=options.runtime_asserts, contracts=options.runtime_contracts)
    warnings: List[str] = []
    try:
        lowered = ir.lower_program(program, gen, text, warnings)
        for fn in lowered.functions:
            ir.optimize(fn, options.passes)
        bytecode = cg.generate_class(lowered, class_name)
    except (ir.IRGenError, cg.CodegenError) as e:
        raise CompileError([f"error[codegen]: {e}"]) from e
    return Module(class_name, bytecode, lowered, warnings)


def write_module(module: Module, outdir: str) -> str:
    os.makedirs(outdir, exist_ok=True)
    path = os.path.join(outdir, module.class_name + ".class")
    with open(path, "wb") as f:
        f.write(module.bytecode)
    shutil.copyfile(RUNTIME_JAR, os.path.join(outdir, "funny-runtime.jar"))
    return path


def ensure_runner(outdir: str) -> None:
    target = os.path.join(outdir, "FunnyRunner.class")
    if os.path.exists(target) and os.path.getmtime(target) >= os.path.getmtime(RUNNER_SOURCE):
        return
    subprocess.run(["javac", "-encoding", "utf-8", "-cp", RUNTIME_JAR, "-d", outdir, RUNNER_SOURCE], check=True)


def java_command(outdir: str, *args: str) -> List[str]:
    classpath = os.pathsep.join([outdir, os.path.join(outdir, "funny-runtime.jar")])
    return ["java", "-cp", classpath, "FunnyRunner", *args]


def dump(kind: str, text: str, class_name: str, options: Options) -> str:
    if kind == "tokens":
        fp = ft.fp
        try:
            tokens = fp.tokenize(text, fp.TRANS, fp.ACCEPT, fp.START, fp.TRAP)
        except ValueError as e:
            raise CompileError([f"error[lexical]: {e}"]) from e
        return "".join(f"{pos:5} {kind_:10} {lexeme}\n" for kind_, lexeme, pos in tokens)
    if kind == "ast":          # desugared and type-annotated
        program = front_end(text, options.infer_locals)
        return json.dumps(ft.fp._serialize(program), indent=2, ensure_ascii=False) + "\n"
    module = compile_source(text, class_name, options)
    if kind == "ir":
        return ir.program_to_text(module.ir)
    return cg.jasmin_listing(module.ir, class_name)


def parse_args(argv=None):
    ap = argparse.ArgumentParser(prog="funnyc", description="Funny -> JVM compiler")
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("source", help="Funny source file")
    common.add_argument("-o", "--out-dir", default="build", help="output directory (default: build)")
    common.add_argument("--class-name", help="name of the generated class (default: from the file name)")
    common.add_argument("--runtime-asserts", action="store_true", help="check assert/assume at run time")
    common.add_argument("--runtime-contracts", action="store_true",
                        help="check requires/ensures/invariant at run time")
    common.add_argument("--opt", default="all",
                        help=f"all | none | comma list of {','.join(ir.PASS_NAMES)}")
    common.add_argument("--no-infer", action="store_true", help="every local must be declared in 'uses'")
    sub = ap.add_subparsers(dest="command", required=True)
    build = sub.add_parser("build", parents=[common], help="compile to a .class file")
    build.add_argument("--dump", choices=("tokens", "ast", "ir", "jasmin"),
                       help="print an intermediate representation instead of writing a class")
    run = sub.add_parser("run", parents=[common], help="compile and execute one function")
    run.add_argument("function")
    run.add_argument("args", nargs="*", help="ints (5) or arrays ([1,2,3])")
    return ap.parse_args(argv)


def main(argv=None) -> int:
    a = parse_args(argv)
    options = Options(a.runtime_asserts, a.runtime_contracts,
                      tuple(ir.select_passes(a.opt, "")), not a.no_infer)
    class_name = a.class_name or class_name_for(a.source)
    try:
        with open(a.source, encoding="utf-8-sig") as f:
            text = f.read()
        if a.command == "build" and a.dump:
            sys.stdout.write(dump(a.dump, text, class_name, options))
            return 0
        module = compile_source(text, class_name, options)
    except CompileError as e:
        print(e, file=sys.stderr)
        print(f"{len(e.messages)} error(s); nothing generated", file=sys.stderr)
        return 1
    except (OSError, UnicodeDecodeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 3
    for w in module.warnings:
        print(f"warning: {w}", file=sys.stderr)
    path = write_module(module, a.out_dir)
    if a.command == "build":
        print(f"wrote {path}")
        return 0

    try:
        ensure_runner(a.out_dir)
        done = subprocess.run(java_command(a.out_dir, class_name, a.function, *a.args),
                              capture_output=True, text=True)
    except (OSError, subprocess.CalledProcessError) as e:
        print(f"error: cannot run the JVM (is a JDK on PATH?): {e}", file=sys.stderr)
        return 3
    status, *values = done.stdout.rstrip("\n").split("\t")
    if status == "OK":
        fn = next(f for f in module.ir.functions if f.name == a.function)
        for (name, _), value in zip(fn.returns, values):
            print(f"{name} = {value}")
        return 0
    if status == "EXC":
        print(f"exception {values[0]}: {values[1]}", file=sys.stderr)
        return 2
    print(done.stdout + done.stderr, file=sys.stderr)
    return 3


if __name__ == "__main__":
    sys.exit(main())
