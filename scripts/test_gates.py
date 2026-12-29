#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Breaks what each gate checks, in a copy of the tree, and expects the gate to fail."""

import os
import pathlib
import queue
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
COMPILED = ["lake", "build", "LeanBootAudit.Compiled"]
DEPENDENCIES = [sys.executable, "scripts/check_dependencies.py"]
UNSAFE = [sys.executable, "scripts/check_unsafe.py"]
TEXTS = [sys.executable, "scripts/check_memory.py"]
IMAGE = [sys.executable, "scripts/check_image.py"]
REPRODUCE = [sys.executable, "scripts/reproduce.py"]
CONFINED = [sys.executable, "scripts/distributions.py", "--confined", "Debian"]
BUDGETS = [sys.executable, "scripts/measure.py", "--budgets", "Ubuntu"]
CARGO = ["cargo", "--config", "term.quiet=true"]
FACE = [*CARGO, "build", "--manifest-path", "rust/Cargo.toml", "-p", "lean-boot-tree"]
SIGNATURES = [sys.executable, "scripts/signature_vectors.py", "--answers"]
REPLAY = [*CARGO, "run", "--manifest-path", "rust/Cargo.toml", "-p", "lean-boot-test"]
DRIVERS = [*CARGO, "test", "--manifest-path", "rust/Cargo.toml", "-p", "lean-boot-virtio"]
LASTS = [*CARGO, "test", "--manifest-path", "rust/Cargo.toml", "-p", "lean-boot-runtime", "lasting"]
TABLES = [*CARGO, "test", "--manifest-path", "rust/Cargo.toml", "-p", "lean-boot-mapping"]
PROMISES = "lean/LeanBoot/Promises/Spec.lean"
KEPT = "lean/LeanBoot/Promises/Theorems.lean"
CORE = "lean/LeanBoot/DeviceTree/Impl.lean"
MAP = "lean/LeanBoot/MemoryMap/Impl.lean"
CADA = ".lake/packages/Cada"
SHA256 = ".lake/packages/LeanSha256"
QUEUE = "lean/LeanBoot/Virtqueue/Impl.lean"
DEVICES = "lean/LeanBoot/Devices/Impl.lean"
PAGES = "lean/LeanBoot/Mapping/Impl.lean"
FACE_CALLS = "rust/lean-boot-tree/build.rs"
START = "rust/lean-boot/src/start.rs"
IMAGES = "rust/lean-boot/src/images.rs"
SECURE = "rust/lean-boot/src/secure_boot.rs"
DISK = "rust/lean-boot-virtio/src/disk.rs"
DATES = "rust/lean-boot/src/dates.rs"
VIRTIO = "rust/lean-boot-virtio/src/lib.rs"
SYSTEMS = "rust/lean-boot/src/filesystems.rs"
FILES = "rust/lean-boot/src/files.rs"
MANAGER = "rust/lean-boot/src/manager.rs"
KEEPER = "rust/lean-boot/src/kept.rs"
LASTING = "rust/lean-boot-runtime/src/lasting.rs"
PART = "rust/lean-boot-runtime/src/part.rs"
SAVER = "rust/lean-boot-runtime/src/part/device.rs"
HEADER = "-- SPDX-License-Identifier: MIT\n"
DOC = "/-- Planted. -/\n"


def firmware(name):
    """The firmware's tests with this name. The others would say nothing about the fault."""
    return [sys.executable, "scripts/test_firmware.py", name]


def hostile(kind, seed):
    """One run with hostile input that meets the fault."""
    return [sys.executable, "scripts/test_hostile.py", "--seed", str(seed), kind]


def append(name, text):
    return lambda tree: (tree / name).write_text((tree / name).read_text() + text)


def replace(name, old, new):
    def change(tree):
        text = (tree / name).read_text()
        assert old in text, f"{name} no longer holds {old!r}"
        (tree / name).write_text(text.replace(old, new, 1))
    return change


def costly(name, old, new):
    """A change whose gate wants large files. The copies share the images that are kept here, and
    the QEMU that is built here."""
    def change(tree):
        replace(name, old, new)(tree)
        for shared in ("rust/target/images", "rust/target/qemu"):
            kept, link = ROOT / shared, tree / shared
            kept.mkdir(parents=True, exist_ok=True)
            link.parent.mkdir(parents=True, exist_ok=True)
            if not link.exists():
                link.symlink_to(kept)
    return change


def plant_module(name, text="", imported=True):
    """Adds a file to a unit of its own, `Planted`."""
    def change(tree):
        path = (tree / "lean/LeanBoot/Planted" / name.replace(".", "/")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(HEADER + text)
        if imported:
            append("lean/LeanBoot.lean", f"import LeanBoot.Planted.{name}\n")(tree)
    return change


def plant_text(text, definition, instructions):
    """Adds a C text, and says in the list of the gate that it is these instructions."""
    def change(tree):
        plant_module("Impl", USES_MEMORY + DOC + f'@[extern c inline "{text}"]\n{definition}\n')(tree)
        replace("scripts/check_memory.py", "EXPECTED = {\n", f'EXPECTED = {{\n    "planted": {instructions},\n')(tree)
    return change


def link_specification(attribute):
    """Exports a function that runs a definition from a specification."""
    def change(tree):
        append("lean/LeanBoot/Clock/Spec.lean", DOC + attribute + "def planted (x : UInt64) : UInt64 := x + 1\n")(tree)
        replace("lean/LeanBoot/Clock/Impl.lean", "import ", "import LeanBoot.Clock.Spec\nimport ")(tree)
        append("lean/LeanBoot/Clock/Impl.lean", EXPORT + "def plantedCall (x : UInt64) : UInt64 := planted x\n")(tree)
    return change


def plant_core(text, signature="uint64_t(uint64_t)"):
    """Adds an exported function to a core, and to the calls its Rust face links."""
    def change(tree):
        append(CORE, "namespace LeanBoot.Core\n" + text + "end LeanBoot.Core\n")(tree)
        call = f'("lean_boot_planted", "(x: u64) -> u64", "{signature}"),'
        replace(FACE_CALLS, "calls: &[", "calls: &[" + call)(tree)
    return change


def plant_crate(user, path, name):
    """Makes one crate use another, and updates the lock file as its author would."""
    def change(tree):
        if not (tree / "rust" / path).exists():
            (tree / "rust" / path / "src").mkdir(parents=True)
            (tree / "rust" / path / "src/lib.rs").write_text("")
            (tree / "rust" / path / "Cargo.toml").write_text(f'[package]\nname = "{name}"\n[workspace]\n')
        replace(f"rust/{user}/Cargo.toml", "[dependencies]\n",
                f'[dependencies]\n{name} = {{ path = "../{path}" }}\n')(tree)
        subprocess.run(["cargo", "metadata", "--offline", "--format-version", "1"],
                       cwd=tree / "rust", check=True, capture_output=True)
    return change


EXPORT = DOC + "@[export lean_boot_planted] "
TEXT = DOC + '@[extern c inline "#1"] '
USES_MEMORY = "import LeanBoot.Memory.Impl\nopen LeanBoot.Core\n"
ALLOCATOR = """
extern crate alloc;
struct Planted;
// SAFETY: none.
unsafe impl core::alloc::GlobalAlloc for Planted {
    unsafe fn alloc(&self, _: core::alloc::Layout) -> *mut u8 {
        core::ptr::null_mut()
    }
    unsafe fn dealloc(&self, _: *mut u8, _: core::alloc::Layout) {}
}
#[global_allocator]
static PLANTED: Planted = Planted;
#[unsafe(no_mangle)]
extern "C" fn planted(x: u64) -> *mut u64 {
    alloc::boxed::Box::into_raw(alloc::boxed::Box::new(x))
}
"""

# What is planted, how, the gate, and what the gate must say.
CASES = [
    ("a session link", append("README.md", "claude.ai/code/" + "session_0123\n"), HYGIENE, "private session"),
    ("no license header", replace("SECURITY.md", "SPDX", "XXXX"), HYGIENE, "SECURITY.md: no `SPDX"),
    ("a trailing space", append("README.md", "x \n"), HYGIENE, "trailing space"),
    ("a link that is not known", lambda tree: (tree / "planted").symlink_to("README.md"), HYGIENE, "planted: a link"),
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
    ("an outside import", plant_module("Spec", "import Lean\n"), LEAN, "is reachable from LeanBoot"),
    ("a file nothing imports", plant_module("Spec", imported=False), AUDIT, "is not imported from"),
    ("a promise that rests on a specification",
     lambda tree: (plant_module("Spec")(tree),
                   replace(PROMISES, "/-!", "import LeanBoot.Planted.Spec\n/-!")(tree)),
     LEAN, "the promises rest on LeanBoot.Planted.Spec"),
    ("a specification that imports code", plant_module("Spec", "import LeanBoot.Clock.Impl\n"),
     LEAN, "LeanBoot.Planted.Spec may not import LeanBoot.Clock.Impl"),
    ("code that rests on more than a refinement", plant_module("Impl", "import LeanBoot.Clock.Theorems\n"),
     LEAN, "LeanBoot.Planted.Impl may not import LeanBoot.Clock.Theorems"),
    ("a refinement that rests on more than a refinement", plant_module("Refinement", "import LeanBoot.Clock.Theorems\n"),
     LEAN, "LeanBoot.Planted.Refinement may not import LeanBoot.Clock.Theorems"),
    ("a file with no role", plant_module("Notes"), LEAN, "LeanBoot.Planted.Notes is outside the layout"),
    ("a file that holds more than its directory",
     lambda tree: (plant_module("Spec.Part")(tree),
                   plant_module("Spec", "import LeanBoot.Planted.Spec.Part\n" + DOC + "def planted : Nat := 0\n")(tree)),
     LEAN, "LeanBoot.Planted.Spec has a directory, and does more"),
    ("a specification that is linked", link_specification(""), COMPILED, "planted is linked, and is in LeanBoot.Clock.Spec"),
    ("a specification that the compiler writes out in linked code", link_specification("@[inline] "),
     COMPILED, "planted is linked, and is in LeanBoot.Clock.Spec"),
    ("a function that runs in the place of the proved one",
     plant_module("Impl", DOC + "def other (x : UInt64) : UInt64 := x + 1\n" +
                  DOC + "@[implemented_by other] def planted (x : UInt64) : UInt64 := x\n"),
     COMPILED, "planted runs other in its place"),
    ("a C text that is not on the list", plant_module("Impl", TEXT + "def planted (x : UInt64) : UInt64 := x\n"),
     COMPILED, "planted is `extern`, and not on the list"),
    ("a load whose C text is not the one that is listed",
     replace("lean/LeanBootAudit/Compiled.lean", '((uint8_t const *)#2)[#3]', '((uint16_t const *)#2)[#3]'),
     COMPILED, "LeanBoot.Core.Input.get does not have the C text"),
    ("a core that says how many rounds it made",
     plant_module("Impl", USES_MEMORY + EXPORT + "def planted (w : UInt64) (m : Mem w) : Mem w :=\n"
                  "  { m.tick with isRounds := (0 = ·), one := ⟨0, rfl⟩ }\n"),
     COMPILED, "planted uses LeanBoot.Core.Mem"),
    ("a core that reads its input from another place",
     plant_module("Impl", USES_MEMORY + EXPORT + "def planted (n : UInt64) (t : Input n) : UInt64 :=\n"
                  "  if h : 0 < n.toNat then ({ t with address := t.address + 1 } : Input n).get 0 h else 0\n"),
     COMPILED, "planted uses LeanBoot.Core.Input"),
    ("a C text whose instructions nobody listed", plant_module("Impl", TEXT + "def planted (x : UInt64) : UInt64 := x\n"),
     TEXTS, "planted: a C text that is not on the list"),
    ("a load of more than a byte",
     plant_text("((uint64_t)((uint16_t const *)#2)[#3])", "def planted {n : UInt64} (t : Input n) (i : UInt64)"
                " (h : i.toNat < n.toNat) : UInt64 := t.get i h", '["ldrb w0, [x1, x2]"]'),
     TEXTS, "planted: compiles to"),
    ("a store that reads past a variable",
     plant_text("({ uint32_t v = (uint32_t)#4; __builtin_memcpy((uint64_t *)#2 + #3, &v, 8); #2; })",
                "def planted {w : UInt64} (m : Mem w) (i v : UInt64) (h : i.toNat < w.toNat) : Mem w := m.set i v h",
                '["mov x0, x1", "str x3, [x1, x2, lsl #3]"]'),
     TEXTS, "planted: not optimized"),
    ("no docstring", append(PROMISES, "def LeanBoot.planted : Nat := 0\n"), LEAN, "missing doc"),
    ("a wrong checksum", replace(PROMISES, "0xedb88320", "0xedb88321"), LEAN, "Crc32/Refinement.lean"),
    ("a hash whose length lies over the end of its message",
     replace("lean/LeanBoot/Sha256/Impl.lean", "if 56 ≤ p then", "if 57 ≤ p then"), LEAN, "Sha256/Refinement.lean"),
    ("a program with bytes after its signatures that nobody hashed",
     replace("lean/LeanBoot/Authenticode/Impl.lean", "start + length = n", "start + length ≤ n"),
     LEAN, "Authenticode/Refinement.lean"),
    ("a list whose last hash is not looked at",
     replace("lean/LeanBoot/HashList/Impl.lean", "search t (n / 48) m", "search t (n / 48 - 1) m"),
     LEAN, "HashList/Refinement.lean"),
    ("a signed list that is one older than allowed",
     replace("lean/LeanBoot/SignedList/Impl.lean", "lowest ≤ long t 7872", "lowest ≤ long t 7872 + 1"),
     LEAN, "SignedList/Refinement.lean"),
    ("a copy of variables whose last bytes are not looked at",
     replace("lean/LeanBoot/SavedVariables/Impl.lean", "tidy m (p + 5) name ∧ tidy m (p + 5 + wordsOf name) data",
             "tidy m (p + 5) name"),
     LEAN, "SavedVariables/Refinement.lean"),
    ("a disk for variables that is known by its first letters",
     replace("lean/LeanBoot/SavedVariables/Impl.lean", " ∧ long t 16 = 1", ""),
     LEAN, "SavedVariables/Refinement.lean"),
    ("variables that are saved over the copy that was read",
     replace("lean/LeanBoot/SavedVariables/Spec.lean", "Place.mk (!second) (r.1 + 1)", "Place.mk second (r.1 + 1)"),
     LEAN, "SavedVariables/Theorems.lean"),
    ("a signature that is right for half of a key",
     replace("lean/LeanBoot/SlhDsa/Impl.lean", "word m 21 = word m 29 ∧ word m 22 = word m 30", "word m 21 = word m 29"),
     LEAN, "SlhDsa/Refinement.lean"),
    ("a chain that is one step short",
     replace("lean/LeanBoot/SlhDsa/Impl.lean", "loop (15 - first)", "loop (14 - first)"),
     LEAN, "SlhDsa/Refinement.lean"),
    ("a core that recurses by itself",
     append(CORE, "set_option linter.unusedVariables false\n" + EXPORT +
            "def planted (x : UInt64) : UInt64 :=\n"
            "  if h : x = 0 then 0 else planted (x / 2) + 1\ntermination_by x.toNat\ndecreasing_by\n"
            "  have : x.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)\n"
            "  simp only [UInt64.toNat_div, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]\n  omega\n"),
     COMPILED, "recurses, but not by the shared loop"),
    ("a core that does not do what its specification says",
     replace(MAP, "owner tag == 3 && first * 4096 == address", "owner tag == 2 && first * 4096 == address"),
     LEAN, "MemoryMap/Refinement/Calls.lean"),
    ("a table that loses a protocol's handle",
     replace("lean/LeanBoot/Handles/Impl.lean", "if word m 0 = 0 then put m 3 (next + 1) else m", "m"),
     LEAN, "Handles/Refinement"),
    ("a loader that takes writable code",
     replace("lean/LeanBoot/Loader/Impl.lean", "flags / 536870912 % 2", "flags / 268435456 % 2"),
     LEAN, "Loader/Refinement"),
    ("page tables whose code can be written",
     replace(PAGES, "2 * 9007199254740992 + 0x781", "2 * 9007199254740992 + 0x701"),
     LEAN, "Mapping/Refinement"),
    ("a device that is mapped where the firmware is",
     replace(PAGES, "if first < word m 11 && word m 6 < last then put m 0 5", "if last < first then put m 0 5"),
     LEAN, "Mapping/Refinement"),
    ("a queue that believes a length no buffer has",
     replace(QUEUE, "ticket ≠ 0 ∧ length ≤ part m (slot * 2) 1 h.2.2", "ticket ≠ 0"),
     LEAN, "Virtqueue/Refinement"),
    ("a read that is taken for whole when it is not",
     replace(DEVICES, "length = writable ∧ status = 0", "length ≤ writable ∧ status = 0"), LEAN, "Devices/Refinement"),
    ("a core that allocates",
     plant_core(EXPORT + "def planted (x : UInt64) : List UInt64 := [x]\n", "lean_object *(uint64_t)"),
     FACE, "does not stand alone"),
    ("a core with a constant",
     plant_core(DOC + "def table : UInt64 := (List.range 9).foldl (fun a b => a * 3 + b.toUInt64) 1\n" +
                EXPORT + "def planted (x : UInt64) : UInt64 := x + table\n"),
     FACE, "writable data"),
    ("a call of another type",
     replace(FACE_CALLS, '"uint64_t(uint64_t)"', '"uint64_t(uint32_t)"'), FACE, "lean_boot_tree_size is not"),
    ("an answer that is not the specification's",
     replace("rust/lean-boot-test/TreeVectors.lean", ".timer => 7", ".timer => 8"), REPLAY, "one differs"),
    ("another answer about memory",
     replace("rust/lean-boot-test/MemoryVectors.lean", ".refused .notFound => [3", ".refused .notFound => [2"),
     REPLAY, "memory map, compiled from Lean: after"),
    ("a region that is asked before its turn",
     replace("rust/lean-boot-blocks/src/lib.rs", "for slot in &mut self.slots {\n            match slot",
             "let taken = self.regions();\n        self.slots[..taken].reverse();\n        for slot in &mut self.slots {\n            match slot"),
     REPLAY, "small blocks: after"),
    ("a small block that is taken for a large one",
     replace("lean/LeanBoot/SmallBlocks/Impl.lean", "bytes ≤ 4096", "bytes < 4096"), LEAN, "SmallBlocks/Refinement"),
    ("another answer about handles",
     replace("rust/lean-boot-test/HandleVectors.lean", ".taken => [3", ".taken => [2"),
     REPLAY, "handles, compiled from Lean: after"),
    ("another answer about programs",
     replace("rust/lean-boot-test/ProgramVectors.lean", ".error .tooMany => [4]", ".error .tooMany => [3]"),
     REPLAY, "programs, compiled from Lean: after"),
    ("another answer about a queue",
     replace("rust/lean-boot-test/QueueVectors.lean", ".refused => [2]", ".refused => [3]"),
     REPLAY, "virtio queue, compiled from Lean:"),
    ("another answer about devices",
     replace("rust/lean-boot-test/DeviceVectors.lean", ".pageFrom a => [11, a,", ".pageFrom a => [11, a + 1,"),
     REPLAY, "devices, compiled from Lean:"),
    ("a number that is loaded twice from a queue",
     replace(VIRTIO, "        self.queue.receive(index, descriptor, length)",
             "        let length = length.max(bus.load32(entry.saturating_add(4)));\n"
             "        self.queue.receive(index, descriptor, length)"),
     DRIVERS, "test result: FAILED"),
    ("a buffer outside the pool",
     replace("rust/lean-boot/src/shared.rs", "if device.link == 0 {", "if device.link < 9 {"),
     firmware("by edges"), "0 of 17 addresses are in the pool"),
    ("a buffer outside the window",
     replace("rust/lean-boot/src/shared.rs", "if lean_boot_device::holds(span(window), (at, size)) {", "if size != 0 {"),
     firmware("a window with a hidden page"), "FAILED  a window with a hidden page"),
    ("a reserved part of a window that a device gets",
     replace("rust/lean-boot/src/shared.rs", "Found::Reserved => !set_aside(f, range),", "Found::Reserved => false,"),
     firmware("another reservation"), "FAILED  a window with another reservation in it"),
    ("a buffer that a device cannot reach",
     costly("rust/lean-boot/src/shared.rs", "if device.link == 0 {", "if device.link != 77 {"),
     CONFINED, "FAILED  Debian 13: no"),
    ("an interrupt that is not acknowledged",
     replace(VIRTIO, "    bus.write(ACKNOWLEDGE, 3);\n", ""), firmware("by edges"), "FAILED  a session"),
    ("devices that go on after boot services",
     replace("rust/lean-boot/src/system.rs", "        s.devices.stop();\n", ""),
     firmware("every service"), "leave.rs:"),
    ("a program that may write to its code",
     replace(IMAGES, "                Use::Code\n", "                Use::Open\n"),
     firmware("writes to its code"), "FAILED  a program that writes to its code"),
    ("code that stays when its memory is given back",
     replace("rust/lean-boot/src/services.rs", "let _ = tables.permit(entry.start, entry.pages, Use::Data);",
             "let _ = tables;"),
     firmware("given back"), "FAILED  code in memory that was given back"),
    ("pointers to the firmware's own data",
     replace("rust/lean-boot/src/pointers.rs", "at != 0 && !own &&", "at != 0 && (own || !own) &&"),
     firmware("every service"), "memory.rs:"),
    ("an interrupt that changes a register",
     replace(START, '    "msr fpsr, x2",\n', ""), firmware("every service"), "events.rs:"),
    ("a watchdog that never comes",
     replace("rust/lean-boot/src/time.rs", "is_some_and(|time| time <= now)", "is_some_and(|_| false)"),
     firmware("never ends"), "FAILED  a program that never ends"),
    ("a map of another size than the proved one",
     replace("rust/lean-boot-memory/src/lib.rs", "ENTRIES: usize = 1024", "ENTRIES: usize = 1000"),
     REPLAY, "memory map, compiled from Lean: the vectors"),
    ("a device tree that programs may overwrite",
     replace("rust/lean-boot/src/memory.rs", "        (tree, Kind::BOOT_DATA),\n", ""),
     firmware("boots at"), "as free, not boot data"),
    ("a reservation block that programs may overwrite",
     replace("rust/lean-boot/src/memory.rs", "Found::Reserved | Found::Pool", "Found::Pool"),
     firmware("block sets aside"), "FAILED  memory that the reservation block sets aside"),
    ("a crate from outside", plant_crate("lean-boot", "../planted", "planted"),
     DEPENDENCIES, "crate planted comes from outside"),
    ("the test program's reader in the firmware", plant_crate("lean-boot", "lean-boot-test", "lean-boot-test"),
     DEPENDENCIES, "crate lean-boot may not use lean-boot-test"),
    ("a Lean package", replace("lake-manifest.json", ' [{"url"', ' [{"name": "planted"}, {"url"'),
     DEPENDENCIES, "Lean package planted"),
    ("Cada at another commit in the manifest", replace("lake-manifest.json", '"rev": "e', '"rev": "f'),
     DEPENDENCIES, "Lean package Cada is not the commit"),
    ("Cada at another commit in the package", replace("lakefile.toml", 'rev = "e', 'rev = "f'),
     DEPENDENCIES, "lakefile.toml requires Cada otherwise"),
    ("Cada with a change of ours", append(f"{CADA}/crates/cada-heap/src/lib.rs", "// Planted.\n"),
     DEPENDENCIES, "Cada is changed: M crates/cada-heap/src/lib.rs"),
    ("Lean-sha256 at another commit in the package", replace("lakefile.toml", 'rev = "6', 'rev = "7'),
     DEPENDENCIES, "lakefile.toml requires LeanSha256 otherwise"),
    ("Lean-sha256 with a change of ours", append(f"{SHA256}/lean/LeanSha256/Hash/Impl.lean", "-- Planted.\n"),
     DEPENDENCIES, "LeanSha256 is changed: M lean/LeanSha256/Hash/Impl.lean"),
    ("another crate of Cada", plant_crate("lean-boot-blocks", "cada/crates/cada-pool", "cada-pool"),
     DEPENDENCIES, "crate cada-pool is not in this gate's list"),
    ("code that rests on Cada's theorems", plant_module("Impl", "import Cada.Heap.Theorems\n"),
     LEAN, "LeanBoot.Planted.Impl may not import Cada.Heap.Theorems"),
    ("unsafe where it may not be",
     append("rust/lean-boot/src/plan.rs", "/// Planted.\n/// # Safety\n/// None.\npub unsafe fn planted() {}\n"),
     UNSAFE, "lean-boot/src/plan.rs: `unsafe` is not allowed here"),
    ("a listed file with no unsafe",
     replace("scripts/check_unsafe.py", "ALLOWED = {", 'ALLOWED = {"lean-boot/src/plan.rs": 1,'),
     UNSAFE, "lean-boot/src/plan.rs: 0 uses of `unsafe`"),
    ("more unsafe in a listed file",
     append("rust/lean-boot/src/pointers.rs", "/// Planted.\n/// # Safety\n/// None.\npub(crate) unsafe fn planted() {}\n"),
     UNSAFE, "uses of `unsafe`, and the list says"),
    ("a firmware that allocates",
     lambda tree: (append(START, ALLOCATOR)(tree),
                   replace(START, "    let image = image();",
                           "    let image = image();\n    core::hint::black_box(planted(asked));")(tree)),
     IMAGE, "the firmware allocates"),
    ("another image header", replace(START, '".quad 0xa"', '".quad 0x8"'), IMAGE, "image header"),
    ("a byte that brings the page tables into the file",
     replace("rust/lean-boot/src/volumes.rs", "sector: [0; SECTOR],", "sector: [1; SECTOR],"), IMAGE, "holds the page tables"),
    ("page tables that name a new table by a plain store",
     replace("rust/lean-boot-mapping/src/lib.rs", "Some(live) => (live.replace)(entry, value),",
             "Some(_) => *entry = value,"),
     TABLES, "live_changes_are_made_with_care --- FAILED"),
    ("a partition table with one partition over another",
     replace("lean/LeanBoot/Partition/Impl.lean", "stop ≤ first ∨ first + length ≤ start", "stop ≤ first ∨ first ≤ start"),
     LEAN, "Partition/Refinement"),
    ("a cluster that is not in the volume",
     replace("lean/LeanBoot/Fat/Impl.lean", "word m 9 + 2 ≤ cluster", "word m 9 + 3 ≤ cluster"), LEAN, "Fat/Refinement"),
    ("a long name that belongs to another entry",
     replace("lean/LeanBoot/Names/Impl.lean", "t.at (s + 13) = sum", "t.at (s + 13) ≤ sum"), LEAN, "Names/Refinement"),
    ("another answer about partitions",
     replace("rust/lean-boot-test/PartitionVectors.lean", ".error .refused => [2]", ".error .refused => [1]"),
     REPLAY, "partition tables, compiled from Lean: after"),
    ("another hash",
     replace("rust/lean-boot-test/HashVectors.lean", "let hash := digest message", "let hash := digest (0 :: message)"),
     REPLAY, "SHA-256, compiled from Lean: after"),
    ("another place that divides a program",
     replace("rust/lean-boot-test/AuthenticodeVectors.lean", "| some p => [1, p.checksum, p.entry, p.rest, p.stop])\n  for", "| some p => [1, p.checksum, p.entry, p.stop, p.stop])\n  for"),
     REPLAY, "hashed bytes, compiled from Lean: after"),
    ("another answer about a list of hashes",
     replace("rust/lean-boot-test/ListVectors.lean", "hash then 1 else 0", "hash then 0 else 1"),
     REPLAY, "hash lists, compiled from Lean: after"),
    ("another answer about a signed list",
     replace("rust/lean-boot-test/SignedListVectors.lean", "if fits lowest (fileOf size numbers) then 1 else 0",
             "if fits lowest (fileOf size numbers) then 0 else 1"),
     REPLAY, "signed lists, compiled from Lean: after"),
    ("another answer about the numbers of copies",
     replace("rust/lean-boot-test/SavedVectors.lean", "if newer a b then 1 else 0", "if newer a b then 0 else 1"),
     REPLAY, "variables on a disk, compiled from Lean: after"),
    ("another answer about a signature",
     replace("rust/lean-boot-test/SignatureVectors.lean", "if answer then 1 else 0", "if answer then 0 else 1"),
     REPLAY, "signatures, compiled from Lean: after"),
    ("a script that finds every signature right",
     costly("scripts/slh_dsa.py", "return node == public[16:]", "return True"),
     SIGNATURES, "slh_dsa.py: 70 of 94 answers"),
    ("another answer about a FAT volume",
     replace("rust/lean-boot-test/FatVectors.lean", "[2, at_.cluster, at_.index]", "[2, at_.cluster, at_.index + 1]"),
     REPLAY, "FAT volumes, compiled from Lean: after"),
    ("another answer about a directory",
     replace("rust/lean-boot-test/NameVectors.lean", "let mut out := [which,", "let mut out := [which + 1,"),
     REPLAY, "directories, compiled from Lean: after"),
    ("a partition that starts where its disk does",
     replace("rust/lean-boot/src/block.rs", "part.first.saturating_add(first)", "first"), firmware("files on"), "files.rs:"),
    ("blocks that are remembered after a write",
     replace(SYSTEMS, "        self.cache.forget(disk);\n", ""),
     firmware("files on"), "files.rs:"),
    ("partitions that are found only at the start",
     replace("rust/lean-boot/src/block.rs", "        filesystems::look_again();\n", ""), firmware("files on"), "files.rs:"),
    ("a program whose new partitions are not looked for",
     replace(IMAGES, "    filesystems::look_again();\n", ""), firmware("files on"), "files.rs:"),
    ("a partition that is taken from its user",
     replace(SYSTEMS, "Err(Status::ACCESS_DENIED) => Err(Status::ACCESS_DENIED)", "Err(Status::ACCESS_DENIED) => Ok(())"),
     firmware("files on"), "files.rs:"),
    ("files of a volume that is gone",
     replace(SYSTEMS, "        self.files.lose(system);\n", ""), firmware("files on"), "files.rs:"),
    ("partitions whose memory is never given back",
     replace(SYSTEMS, "                let _ = s.memory.free_pool(interface);\n", "                let _ = (&s, interface);\n"),
     firmware("files on"), "files.rs:"),
    ("partitions that go because a disk fails",
     replace(SYSTEMS, "    if found.failed {", "    if found.failed && place > DISKS {"),
     firmware("fails once"), "files.rs:"),
    ("a disk that is forgotten when it fails",
     replace(SYSTEMS, "Err(Status::DEVICE_ERROR) => done = Err(Status::DEVICE_ERROR),", "Err(Status::DEVICE_ERROR) => {}"),
     firmware("fails once"), "files.rs:"),
    ("a file that is read past the room for it",
     replace(FILES, "let count = left.min(room);", "let count = left.min(room.saturating_add(1));"),
     firmware("damaged disks, seed 0"), "files.rs:"),
    ("a directory whose memory is never given back",
     replace(FILES, "    if let Sort::Directory { copy, .. } = open.sort {\n        let _ = s.memory.free_pool(copy.at);\n    }\n", ""),
     firmware("damaged disks, seed 0"), "files.rs:"),
    ("a damaged table that is used",
     replace("lean/LeanBoot/Partition/Impl.lean", "checksum ≠ word m 5", "checksum = word m 5 + 1"), LEAN, "Partition/Refinement"),
    ("another answer about page tables",
     replace("rust/lean-boot-test/MappingVectors.lean", ".inRam => 5", ".inRam => 4"),
     REPLAY, "page tables, compiled from Lean: after"),
    ("a variable that is changed with other attributes",
     replace("lean/LeanBoot/Variables/Impl.lean", "load m (p + 4) ≠ attributes then", "load m (p + 4) < attributes then"),
     LEAN, "Variables/Refinement"),
    ("a boot order that goes past its end",
     replace("lean/LeanBoot/BootOrder/Impl.lean", "if i < d / 2 then", "if i ≤ d / 2 then"), LEAN, "BootOrder/Refinement"),
    ("a load option that starts though it is not active",
     replace("lean/LeanBoot/LoadOption/Impl.lean", "t.word 0 % 2 = 1 &&", "t.word 0 % 2 < 2 &&"),
     LEAN, "LoadOption/Refinement"),
    ("strings that are not looked at",
     replace("lean/LeanBoot/Hii/Impl.lean", "if kind = 4 then strings t p stop m", "if kind = 4 then put m 27 1"),
     LEAN, "Hii/Refinement"),
    ("a leap day in the year 2100",
     replace("lean/LeanBoot/Clock/Impl.lean", "(year % 100 != 0 || year % 400 == 0)", "(year % 100 != 0 || year % 100 == 0)"),
     LEAN, "Clock/Refinement"),
    ("another answer about the variables",
     replace("rust/lean-boot-test/VariableVectors.lean", "| none => [1, 0]", "| none => [2, 0]"),
     REPLAY, "variables, compiled from Lean: after"),
    ("another answer about a load option",
     replace("rust/lean-boot-test/BootVectors.lean", "| .off => [2, 0", "| .off => [1, 0"), REPLAY, "compiled from Lean: after"),
    ("another answer about a package",
     replace("rust/lean-boot-test/PackageVectors.lean", "then [2, c.from_]", "then [3, c.from_]"),
     REPLAY, "packages, compiled from Lean: after"),
    ("a runtime part that uses the platform's register",
     replace(PART, '    "mov x3, x0",\n', '    "mov x18, x0",\n    "mov x3, x18",\n'),
     IMAGE, "uses the platform's register"),
    ("a runtime part that can panic",
     replace(PART, "    own.moved = 1;\n", "    own.moved = 1;\n    assert!(size != 77);\n"),
     IMAGE, "the_runtime_part_can_panic"),
    ("a runtime part that holds an address",
     append(PART, "#[used]\nstatic PLANTED: extern \"efiapi\" fn(u32, Status, u64, Address) = reset_system;\n"),
     IMAGE, "the runtime part holds an address"),
    ("a runtime table that is moved and not sealed",
     replace(PART, "(*table).crc32 = sum;", "(*table).crc32 = !sum;"), firmware("new addresses"), "moved.rs:"),
    ("a next option that counts more than once",
     replace(MANAGER, "if next.0 != 0 {", "if next.0 == 1 {"), firmware("load options"), "FAILED  load options"),
    ("a program that is started without its load options",
     replace(MANAGER, "with(|s| give(s, handle, what.data));", "with(|s| give(s, handle, what.data).or(Ok((0, 0))));"),
     firmware("load options"), "FAILED  a machine without memory"),
    ("an option's program without a watchdog",
     replace(MANAGER, "        time::set_watchdog(s, PATIENCE);\n", "        time::set_watchdog(s, PATIENCE * 0);\n"),
     firmware("does not end"), "FAILED  a started option"),
    ("an update that takes packages with another GUID",
     replace("rust/lean-boot/src/hii.rs", "from, of.kind, of.guid)", "from, of.kind, None)"),
     firmware("every service"), "packages.rs:"),
    ("a list of packages that is taken though it is not good",
     replace("rust/lean-boot/src/hii.rs", "good.then_some(length)", "(good || length != 0).then_some(length)"),
     firmware("every service"), "packages.rs:"),
    ("an image with another digest than the one that is stated",
     replace("image.sha256", "  lean-boot.img", "0  lean-boot.img"), REPRODUCE, "image.sha256 is not that of the image"),
    ("an image that depends on where it is built",
     lambda tree: (replace(START, '"lean-boot {} at', 'concat!(env!("CARGO_MANIFEST_DIR"), " {} at')(tree),
                   replace(START, 'device tree at {:#x}, {} findings",', 'device tree at {:#x}, {} findings"),')(tree)),
     [*REPRODUCE, "--write"],
     "depends on where it is built"),
    ("a start that panics on a damaged tree",
     replace(START, "plan::interrupts(&mut tables, &findings)?", "plan::interrupts(&mut tables, &findings).unwrap()"),
     hostile("damaged device trees", 5), "the firmware panics"),
    ("a loader that panics on a damaged program",
     replace(IMAGES, 'Refusal::Malformed => ("malformed", Status::LOAD_ERROR)', "Refusal::Malformed => panic!()"),
     hostile("damaged disks", 58), "the firmware panics"),
    ("a driver that can panic, which is in the runtime part too",
     replace(DISK, "            if !whole(", "            assert!(status == 0 && length == flight.writable);\n            if !whole("),
     IMAGE, "the_runtime_part_can_panic"),
    ("a firmware that panics when a disk lies",
     replace("rust/lean-boot/src/block.rs", "Progress::Failed => return Err(Status::DEVICE_ERROR),", "Progress::Failed => panic!(),"),
     hostile("a disk that lies", 2), "the firmware panics"),
    ("a driver that leaves the pool",
     replace("rust/lean-boot/src/shared.rs", "if device.link == 0 {", "if device.link != 77 {"),
     hostile("a disk that lies", 0), "the firmware names memory outside of the pool"),
    ("a machine that does not start, in a test with hostile input",
     replace("scripts/test_hostile.py", '"virtio-rng-device"', '"no-such-device"'),
     hostile("a disk that lies", 0), "QEMU itself failed"),
    ("a program that is not checked",
     replace(IMAGES, "    let file = secure_boot::check(s, file)?;\n", ""),
     firmware("a list of other"), "FAILED  a list of other programs"),
    ("a program that is checked in the memory of its caller",
     replace(IMAGES, "secure_boot::list(&s.reach).is_some()", "secure_boot::list(&s.reach).is_some_and(<[u8]>::is_empty)"),
     firmware("with Secure Boot"), "secure.rs:"),
    ("a program with the bytes that were not hashed",
     replace(SECURE, "        unhashed.fill(0);\n", "        let _ = unhashed;\n"), firmware("with Secure Boot"), "secure.rs:"),
    ("a list that is larger than its page and allows everything",
     replace(SECURE, "    Some(list.flatten().unwrap_or_default())", "    list.flatten()"),
     firmware("larger than its page"), "FAILED  a list that is larger than its page"),
    ("a signed list whose signature is not checked",
     replace(SECURE, "if lean_boot_signature::signed(&key, bytes).is_none() {", "if false {"),
     firmware("by another key"), "FAILED  a signed list by another key"),
    ("a signed list whose number is not looked at",
     replace(SECURE, "if !fits(bytes, lowest) {", "if !fits(bytes, 0) {"),
     firmware("a number that is too low"), "FAILED  a signed list with a number that is too low"),
    ("a signed list that is not in `db`",
     replace(SECURE, "        runtime::allowed(s.own, all)\n", "        let _ = all;\n        Ok(())\n"),
     firmware("programs from memory with a signed"), "secure.rs:"),
    ("a variable of Secure Boot that programs can write",
     replace("rust/lean-boot-runtime/src/services.rs", "&& name == own.name())", "&& name == own.name() && name != ALLOWED)"),
     firmware("with Secure Boot"), "secure.rs:"),
    ("a disk for variables that is not reserved",
     replace(CORE, 'v != 0 && is% t p (length v) "reserved"', 'v != 0 && is% t p (length v) "disabled"'),
     LEAN, "DeviceTree/Refinement"),
    ("a pool for variables of one frame",
     replace(DEVICES, "131072 ≤ length", "65536 ≤ length"), LEAN, "Devices/Refinement"),
    ("a pool for variables that another device has too",
     replace(KEEPER, "if users.any(|user| user.start != device.start) {", "if users.any(|user| user.start == 0) {"),
     firmware("the pool of the others"), "FAILED  a disk for variables with the pool of the others"),
    ("a window for variables",
     replace(KEEPER, "if pool.kind == Found::Pool =>", "if pool.length != 0 =>"),
     firmware("variables with a window"), "FAILED  a disk for variables with a window"),
    ("a disk for variables without its mark",
     replace(LASTING, "            disk.write(0, first)?;\n", ""), LASTS, "lasting_variables_are_there_again"),
    ("a mark that is not flushed before the copy",
     replace(LASTING, "            disk.write(0, first)?;\n            disk.flush()?;\n", "            disk.write(0, first)?;\n"),
     LASTS, "a_cut_leaves_the_old_variables_or_the_new"),
    ("variables that are saved over the last good copy",
     replace(LASTING, "            place(self.place.second),", "            place(!self.place.second),"),
     LASTS, "a_cut_leaves_the_old_variables_or_the_new"),
    ("variables that are not flushed",
     replace(LASTING, "        )?;\n        disk.flush()?;\n", "        )?;\n"), LASTS, "lasting_variables_are_there_again"),
    ("a disk of somebody else that is taken for variables",
     replace(LASTING, "if lean_boot_saved::kind(part) != Kind::Blank {", "if lean_boot_saved::kind(part) == Kind::Ours {"),
     LASTS, "what_belongs_to_somebody_else_is_left_alone"),
    ("a variable that changed though it was not saved",
     replace(LASTING, "        store.words().copy_from_slice(before);\n", "        let _ = (store, before);\n"),
     firmware("gets stuck"), "lasting.rs:"),
    ("a save that waits for too long",
     replace(KEEPER, "const PATIENCE: u64 = 5000;", "const PATIENCE: u64 = 7000;"), firmware("gets stuck"), "lasting.rs:"),
    ("a next option that is followed though it is still on the disk",
     replace(MANAGER, "        if taken.is_err() {", "        if taken.is_err() && order.0 == 1 {"),
     firmware("written any more"), "FAILED  a disk for variables that cannot be written any more"),
    ("a disk for variables that goes on after boot services",
     replace("rust/lean-boot/src/system.rs", "            kept.stop();\n", "            let _ = kept;\n"),
     firmware("variables that last"), "lasting.rs:"),
    ("a variable that an operating system changes though it does not last",
     replace("lean/LeanBoot/Variables/Impl.lean", "load m (p + 4) ≠ 7) ∨", "load m (p + 4) < 7) ∨"),
     LEAN, "Variables/Refinement"),
    ("a save of an operating system over what somebody else has saved",
     replace(SAVER, "if !saved.is_as_before(disk, copy)? {", "if !saved.is_as_before(disk, copy)? && copy.is_empty() {"),
     firmware("somebody else has written to"), "lasting.rs:"),
    ("a save of an operating system that waits for too long",
     replace(SAVER, "const PATIENCE: u64 = 5;", "const PATIENCE: u64 = 7;"),
     firmware("does not answer the operating system"), "lasting.rs:"),
    ("a disk that is asked again after it has failed",
     replace(PART, "    if disk.failed {", "    if disk.failed && disk.room == 0 {"),
     hostile("lies to an operating system", 4), "lasting.rs:"),
    ("a device that is left on after a save",
     replace(SAVER, "    disk.stop();\n", "    let _ = &mut disk;\n"), firmware("an operating system saves"), "lasting.rs:"),
    ("a device whose registers are not in the memory map",
     replace(KEEPER, "    s.memory.add_registers(first, pages);\n", "    let _ = (first, pages);\n"),
     firmware("an operating system saves"), "lasting.rs:"),
    ("registers that are used at their old address",
     replace(PART, "= (registers, area, room);", "= (disk.registers.max(registers & 0), area, room);"),
     firmware("saved at new addresses"), "FAILED  variables that are saved at new addresses"),
    ("a runtime part that names memory outside of its pool",
     replace(SAVER, "        base: kept.base,", "        base: kept.base.wrapping_add(0x2_0000),"),
     hostile("lies to an operating system", 0), "the runtime part names memory outside of the pool"),
    ("variables of the firmware that come from a disk",
     replace("rust/lean-boot/src/kept.rs", "        runtime::forget_own(s.own);\n", ""),
     firmware("firmware's own"), "FAILED  a disk with variables that are the firmware's own"),
    ("settings that weaken shim and come from a disk",
     replace(KEEPER, "secure_boot::list(&s.reach).is_none()", "s.signed.is_empty()"),
     firmware("own with Secure Boot"), "lasting.rs:"),
    ("an image that comes with a list",
     replace(START, '    ".zero {rest}",\n', '    ".byte 1; .zero {rest} - 1",\n'), IMAGE, "comes with a list"),
    ("a file that is too large",
     append(START, "#[used]\nstatic PLANTED: [u8; 200_000] = [1; 200_000];\n"), IMAGE, "bytes, and 655360 are agreed"),
    ("too much memory",
     append(START, "#[used]\nstatic PLANTED: [AtomicU8; 400_000] = [const { AtomicU8::new(0) }; 400_000];\n"),
     IMAGE, "bytes of memory, and 1884160 are agreed"),
    ("a start that takes too many instructions",
     costly(MANAGER, "    let mut failed = 0;\n",
            "    for round in 0..3_000_000u32 {\n        core::hint::black_box(round);\n    }\n    let mut failed = 0;\n"),
     BUDGETS, "too many instructions"),
    ("a program that is hashed twice",
     costly(SECURE, "    let hash = lean_boot_sha256::of_all(&pieces);\n",
            "    let hash = lean_boot_sha256::of_all(&pieces);\n    core::hint::black_box(lean_boot_sha256::of_all(&pieces));\n"),
     BUDGETS, "with Secure Boot: too many instructions"),
    ("a start that asks devices too often",
     costly(DATES, "registers.write(CONTROL, 1);", "(0..500).for_each(|_| registers.write(CONTROL, 1));"),
     BUDGETS, "too many accesses of device registers"),
]


WORKERS = 4
# What builds make. That of Cargo is used again for the next fault in the same copy.
BUILT = {".git", ".lake", "target", "__pycache__"}


def contents(tree):
    """Every file that is not built."""
    found = {}
    for root in (tree, tree / CADA, tree / SHA256):
        for directory, names, files in os.walk(root):
            names[:] = [name for name in names if name not in BUILT]
            paths = [pathlib.Path(directory) / name for name in files]
            found |= {path: path.read_bytes() for path in paths}
    return found


class Copy:
    """A copy of the tree, which one fault after the other is planted in."""

    def __init__(self, directory):
        self.tree = pathlib.Path(directory) / "tree"
        # Lake wants to find the repositories of its packages, but not ours.
        shutil.copytree(ROOT, self.tree, symlinks=True, ignore=lambda directory, names: {
            name for name in names if name == "target" or name == ".git" and directory == str(ROOT)})
        subprocess.run(["git", "init", "-q"], cwd=self.tree, check=True)
        self.good = contents(self.tree)

    def restore(self):
        """Takes a fault out. Each file that it changed is written again, and so is newer than
        what was built from it."""
        now = contents(self.tree)
        changed = {path for path in now.keys() | self.good.keys() if now.get(path) != self.good.get(path)}
        for path in changed:
            if path in self.good:
                path.write_bytes(self.good[path])
            else:
                path.unlink()
        # Lean's own builds go by what files hold, so those of the good tree are good again.
        if any(path.is_relative_to(self.tree / "lean") for path in changed):
            shutil.rmtree(self.tree / ".lake", ignore_errors=True)
            if (ROOT / ".lake").exists():
                shutil.copytree(ROOT / ".lake", self.tree / ".lake", symlinks=True)


def run(case, copies):
    """What the gate missed, or `None` if it caught the fault."""
    _, change, gate, expected = case
    copy = copies.get()
    try:
        change(copy.tree)
        done = subprocess.run(gate, cwd=copy.tree, capture_output=True, text=True)
        copy.restore()
    finally:
        copies.put(copy)
    said = done.stdout + done.stderr
    if done.returncode != 0 and expected in said:
        return None
    return f"exit {done.returncode}, expected {expected!r} in:\n{said[-2000:]}"


def main():
    # With words, only the faults whose names hold one of them. With `--share 2/3`, every third
    # fault from the second on, so that machines can divide them.
    words, share, shares = sys.argv[1:], 1, 1
    if words[:1] == ["--share"]:
        share, shares = map(int, words[1].split("/"))
        words = words[2:]
    if not 1 <= share <= shares:
        sys.exit("there is no such share")
    cases = [c for c in CASES if not words or any(word in c[0] for word in words)][share - 1::shares]
    failed = 0 if cases else 1
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(WORKERS) as pool:
        copies = queue.SimpleQueue()
        for i in range(min(WORKERS, len(cases))):
            copies.put(Copy(pathlib.Path(directory) / str(i)))
        for case, missed in zip(cases, pool.map(lambda case: run(case, copies), cases)):
            failed += missed is not None
            print(f"MISSED  {case[0]}: {missed}" if missed else f"ok      {case[0]}")
    print(f"gates: {len(cases) - failed} of {len(cases)} planted faults caught")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
