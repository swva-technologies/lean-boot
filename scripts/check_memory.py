#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Holds each trusted C text to the instructions that it must be on the target.

`lean/LeanBootAudit/Alone.lean` makes a function of each C text that a core can hold, and Lean writes their C. This
compiles that twice and reads the machine code:

* **Optimized, as a core is,** a function is the instructions listed here and nothing else.
* **Not optimized,** it makes no access outside its stack but the one listed, of the same width. The optimizer
  assumes that a text never reads past a variable, so a text that does can look right in the first form.

What a register holds follows from the order of the parameters. A person still has to compare this list with the
Lean definitions in `lean/LeanBoot/Memory/Impl.lean`, and in Cada's files `Memory/Impl.lean` and `Word/Impl.lean`.
"""

import re
import sys
import tempfile

from rust_tools import ROOT, llvm, run

MADE = ROOT / ".lake/build/ir/LeanBootAudit/Alone.c"

# For each C text, its instructions. A store gives the memory back, by a move to x0 or because it is there.
EXPECTED = {
    # The first argument is a size, in x0. Then come the address, in x1, and the place, in x2.
    "LeanBoot_Core_Input_get": ["ldrb w0, [x1, x2]"],
    "LeanBoot_Core_Mem_get": ["ldr x0, [x1, x2, lsl #3]"],
    "LeanBoot_Core_Mem_set": ["mov x0, x1", "str x3, [x1, x2, lsl #3]"],
    # Cada's have no size. Its guess is a count of zeros, and no memory.
    "Cada_Core_Mem_get": ["ldr x0, [x0, x1, lsl #3]"],
    "Cada_Core_Mem_set": ["str x2, [x0, x1, lsl #3]"],
    "Cada_Core_guess": ["rbit x8, x0", "clz x0, x8"],
}

# What Lean calls a function of `Alone.lean`, wherever the text that it stands for is declared.
PREFIX = "lp_LeanBoot_LeanBootAudit_Alone_"
FUNCTION = re.compile(r"^[0-9a-f]+ <(.+)>:$")
INSTRUCTION = re.compile(r"^\s+[0-9a-f]+:\s+(\S+)\s*(.*?)\s*(?://.*)?$")
ACCESS = re.compile(r"^(ldr|ldur|ldrb|ldurb|str|stur|strb|sturb) ([wx])\d+, \[(\w+)")
# What code that is not optimized does besides: it computes, and jumps to its next line.
NO_ACCESS = {"add", "sub", "mov", "b", "ret", "rbit", "clz", "subs", "csel", "cset", "cmp"}


def compiled(tools, level, directory):
    """The instructions of each function that stands for a C text. Lean may make one of them twice, the second
    time without the arguments that do not run."""
    built = f"{directory}/alone{level}.o"
    # As `rust/core-build/core.rs` compiles a core.
    run([f"{tools}/bin/clang", "--target=aarch64-unknown-none", "-mgeneral-regs-only", "-mstrict-align",
         "-ffixed-x18", "-std=c11", level, "-ffreestanding", "-nostdinc", "-isystem", f"{tools}/include/clang",
         "-isystem", f"{tools}/include", "-c", str(MADE), "-o", built])
    found, code = {}, None
    for line in run([llvm("llvm-objdump"), "-d", "--no-show-raw-insn", built]).splitlines():
        if start := FUNCTION.match(line):
            name = start[1]
            code = None
            # Not the functions for boxed values, which no core uses, nor the module's initializer.
            if name.startswith(PREFIX) and not name.endswith("___boxed"):
                code = found.setdefault(name, [])
        elif code is not None and (instruction := INSTRUCTION.match(line)):
            code.append(f"{instruction[1]} {instruction[2]}".strip())
    return found


def outside_stack(code):
    """The accesses of some code to memory that is not its stack, as an instruction and a width."""
    for instruction in code:
        access = ACCESS.match(instruction)
        if access:
            if access[3] != "sp":
                yield access[1].replace("ur", "r"), access[2]
        elif instruction.split()[0] not in NO_ACCESS:
            yield instruction, "is not known to this check"


def problems(tools, directory):
    """What is wrong, a line for each."""
    seen = set()
    for level in ("-O2", "-O0"):
        for symbol, code in compiled(tools, level, directory).items():
            name = symbol.removeprefix(PREFIX).removesuffix("___redArg")
            seen.add(name)
            wanted = EXPECTED.get(name)
            if wanted is None:
                yield f"{name}: a C text that is not on the list"
            elif level == "-O2" and code != [*wanted, "ret"]:
                yield f"{name}: compiles to {code}, and not to {wanted}"
            elif level == "-O0":
                accesses, due = list(outside_stack(code)), list(outside_stack(wanted))
                if accesses != due:
                    yield f"{name}: not optimized, reaches memory by {accesses}, and not by {due}"
    for name in sorted(EXPECTED.keys() - seen):
        yield f"{name}: on the list, but there is no such C text"


def main():
    run(["lake", "-d", str(ROOT), "build", "LeanBootAudit.Alone:c"])
    tools = run(["lake", "-d", str(ROOT), "env", "lean", "--print-prefix"]).strip()
    with tempfile.TemporaryDirectory() as directory:
        wrong = sorted(set(problems(tools, directory)))
    for line in wrong:
        print(line, file=sys.stderr)
    print(f"C texts: {len(EXPECTED)} on the list, {len(wrong)} problems")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
