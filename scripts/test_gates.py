#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Breaks what each gate checks, in a copy of the tree, and expects the gate to fail."""

import pathlib
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
HYGIENE = [sys.executable, "scripts/hygiene.py", "."]
LEAN = ["lake", "build"]
# As `check.sh` runs it, since a cached build does not see a file nothing imports.
AUDIT = ["lake", "env", "lean", "lean/LeanBootAudit/Audit.lean"]
PROMISES = "lean/LeanBoot/Promises.lean"
KEPT = "lean/LeanBootAudit/Kept.lean"
SPEC = "lean/LeanBoot/Spec/Planted.lean"
HEADER = "-- SPDX-License-Identifier: MIT\n"
DOC = "/-- Planted. -/\n"


def append(name, text):
    return lambda tree: (tree / name).write_text((tree / name).read_text() + text)


def replace(name, old, new):
    def change(tree):
        text = (tree / name).read_text()
        assert old in text, f"{name} no longer holds {old!r}"
        (tree / name).write_text(text.replace(old, new, 1))
    return change


def plant_spec(text, imported=True):
    def change(tree):
        (tree / SPEC).parent.mkdir(parents=True, exist_ok=True)
        (tree / SPEC).write_text(HEADER + text)
        if imported:
            append("lean/LeanBoot.lean", "import LeanBoot.Spec.Planted\n")(tree)
    return change


# What is planted, how, the gate, and what the gate must say.
CASES = [
    ("a session link", append("README.md", "claude.ai/code/" + "session_0123\n"), HYGIENE, "private session"),
    ("no license header", replace("SECURITY.md", "SPDX", "XXXX"), HYGIENE, "SECURITY.md: no `SPDX"),
    ("a trailing space", append("README.md", "x \n"), HYGIENE, "trailing space"),
    ("another version", replace("lakefile.toml", 'version = "', 'version = "9'), HYGIENE, "states version"),
    ("an axiom", append(KEPT, DOC + "axiom planted : False\n"), LEAN, "is an axiom declaration"),
    ("a sorry", append(KEPT, DOC + "theorem planted : 1 = 2 := sorry\n"), LEAN, "sorry"),
    ("native_decide", append(KEPT, DOC + "theorem planted : 2 = 2 := by native_decide\n"), LEAN, "depends on"),
    ("a promise that is assumed",
     append(KEPT, DOC + "theorem planted (m : LeanBoot.MemoryMap.Machine)\n    (h : LeanBoot.MemoryMap.Promise m) : LeanBoot.MemoryMap.Promise m := h\n"),
     LEAN, "concludes a promise from an assumption"),
    ("a promise kept by a stand-in",
     append(KEPT, DOC + "theorem planted : LeanBoot.Loader.Promise fun _ => none := by\n  constructor <;> intros <;> contradiction\n"),
     LEAN, "is not about a running core"),
    ("an outside import", plant_spec("import Lean\n"), LEAN, "is reachable from LeanBoot"),
    ("a file nothing imports", plant_spec("", imported=False), AUDIT, "is not imported from"),
    ("a promise that rests on a specification",
     lambda tree: (plant_spec("")(tree),
                   replace(PROMISES, "/-!", "import LeanBoot.Spec.Planted\n/-!")(tree)),
     LEAN, "from a layer it may not"),
    ("no docstring", append(PROMISES, "def LeanBoot.planted : Nat := 0\n"), LEAN, "missing doc"),
    ("a wrong checksum", replace(PROMISES, "0xedb88320", "0xedb88321"), LEAN, "crc32"),
]


def run(case):
    """What the gate missed, or `None` if it caught the fault."""
    _, change, gate, expected = case
    with tempfile.TemporaryDirectory() as directory:
        tree = pathlib.Path(directory) / "tree"
        shutil.copytree(ROOT, tree, ignore=shutil.ignore_patterns(".git"))
        subprocess.run(["git", "init", "-q"], cwd=tree, check=True)
        change(tree)
        done = subprocess.run(gate, cwd=tree, capture_output=True, text=True)
    said = done.stdout + done.stderr
    if done.returncode != 0 and expected in said:
        return None
    return f"exit {done.returncode}, expected {expected!r} in:\n{said[-2000:]}"


def main():
    failed = 0
    with ThreadPoolExecutor(max_workers=2) as pool:
        for case, missed in zip(CASES, pool.map(run, CASES)):
            failed += missed is not None
            print(f"MISSED  {case[0]}: {missed}" if missed else f"ok      {case[0]}")
    print(f"gates: {len(CASES) - failed} of {len(CASES)} planted faults caught")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
