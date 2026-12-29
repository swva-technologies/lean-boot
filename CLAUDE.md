<!-- SPDX-License-Identifier: MIT -->
# CLAUDE.md — lean-boot project rules

These rules bind every contributor, human or agent. This file holds durable rules
only: status and order of work are in `planning/PLAN.md`, decisions in
`docs/DECISIONS.md`.

## What this project is

lean-boot is a UEFI firmware that runs inside the guests of Odo, a virtual machine
monitor for the seLe4n microkernel. It reads a disk, finds a boot loader and starts it.
Decisions on outside data are made by cores proved in Lean and linked into Rust.
Lean 4.37.1, workspace version `0.15.2`.

## Commands

```bash
scripts/setup_lean.sh   # install the pinned Lean toolchain
scripts/check.sh        # everything CI runs; run it before every pull request
lake build              # the Lean side alone
scripts/test_firmware.py   # the firmware and the cores, under QEMU
scripts/test_gates.py      # each gate against its planted fault
scripts/test_hostile.py    # damaged trees and disks, and a disk that lies
scripts/distributions.py   # Debian, Ubuntu and Fedora to a login prompt; --confined as Odo confines devices
scripts/reproduce.py       # the image from two directories; --write states its SHA-256
scripts/secure_boot.py     # makes an image that starts only the programs that are named, and signs lists of more
scripts/slh_dsa.py         # makes keys, and signs files with them
scripts/signature_vectors.py   # the script and the core for signatures, against NIST's vectors
scripts/measure.py         # what a start costs, for the documents
```

## Boundaries

- **The firmware is guest code.** Never put a UEFI service in Odo's monitor, and never
  add a private call between the firmware and Odo.
- **Nothing here may become an assumption of Odo's isolation theorem.** A bug in the
  firmware may cost its own guest and nothing else.
- **The device tree is the only description of the machine.** Hard-code no address, no
  interrupt number and no RAM size. `docs/PLATFORM_CONTRACT.md` is the whole contract.
- **Out of scope until the maintainer decides:** network boot, capsule updates, TPM, ACPI,
  graphics, a shell, option ROMs and booting from optical images. Leave no stubs for them.
  Secure Boot and variables that survive a restart are built only as decisions D62 to D64 say.

## Proofs

- **No `sorry`, `admit`, `axiom` or `native_decide`.** Only `propext`,
  `Classical.choice` and `Quot.sound`.
- **A promise changes only in `lean/LeanBoot/Promises/Spec.lean`,** in a pull request that
  says so. If one is false or too strong, stop and report it. Never weaken it quietly.
- **`LeanBoot` imports only Lean core and `Std`,** and the pinned first-party libraries
  that `docs/DECISIONS.md` names. A specification never imports a core or a proof.
- **One directory for each unit,** a thing that is specified (decision D69). `Spec.lean` has definitions and
  statements, `Impl.lean` the code that runs, `Refinement.lean` the proof that the two agree, and
  `Theorems.lean` everything else that is proved. Leave out a file that would be empty. A file past about
  2,000 lines becomes a directory of its name, and then only imports what is in there.
- **What a file may import follows from its name.** `Spec` imports only `Spec`. `Impl` and `Refinement` import
  anything but `Theorems`. `Theorems` imports anything. All linked code is in an `Impl` file. The two audits in
  `lean/LeanBootAudit/` hold this. If something fits none of the four files, report it. Do not add a fifth.
- **The running code is the proved code.** A unit's specification says what a core
  does, its implementation is the code that runs, and its refinement proves that they agree. Never write a core
  a second time in Rust. The one exception is a direct Rust version in the test program,
  for comparing instruction counts; nothing else may use it.
- **A core stands alone.** It works on machine words and on memory the caller gives it,
  allocates nothing, is total on every input, and links with no other code. At most one
  changed memory passes through a call: Lean allocates to return two.
- **Only `Memory` makes a memory or an input,** and no core looks at an address. When they run they are addresses, so
  a core that made one could say what it likes of it.
- **Each C text (`extern`) is listed twice:** by its form in `LeanBootAudit/Compiled.lean`, and by its instructions on the target in
  `scripts/check_memory.py`. A new or changed one goes on both in a pull request that says so. `implemented_by` is refused.
- **A core's loops go through the one shared loop function,** which counts rounds, so
  that the bound on its work is about the code that runs.
- `autoImplicit` is off and every declaration has a docstring.

## Rust

- Rust 1.94.1, `no_std`, no `alloc`, no global allocator, target
  `aarch64-unknown-none-softfloat`.
- **Rust does not decide on outside data.** It holds startup, turning on the page tables,
  device registers, the UEFI calling interface and the order in which cores are called. What
  is mapped, and with which rights, is the mapping core's to say.
- **`unsafe` lives in a short list of modules:** startup, page tables, device registers,
  the UEFI calling interface and the core faces. A gate on the compiler's own output holds
  the list. Each block has a `// SAFETY:` comment.
- Nothing panics on data from outside. Overflow checks stay on in release builds.
- **Read a field that a device can change once, copy it out of the pool, then check the
  copy.**
- **A device gets no address outside of the pool or window that its node names.** It never falls
  back to ordinary RAM.
- **Never hold a borrow of global state across a call out of the firmware.** A program's
  notification function can call back in.
- Wait with `WFI`, never by spinning, but for a save while the operating system runs (D76, D78). Keep device register accesses few.
- The firmware's own pages are never both writable and executable, nor are those of a
  program it loads. Only memory a program allocates as code may be both (decision D8).
- Runtime code is a separate part, with no absolute pointers and no use of boot-time
  state.

## Dependencies

- **No third-party code,** `uefi` and `r-efi` included. Write interface types from the
  UEFI specification.
- Cada (allocation), Lean-gz (CRC-32) and Lean-sha256 may be used, each pinned to one commit and named
  in the dependency gate. Do not prove again what they prove. Cada's crates come from the checkout that
  Lake makes in `.lake/packages` (D70); never change it there.
- Tools: Cargo and the `llvm-tools` of its toolchain, Lake, the C compiler in Lean's
  toolchain, Python 3's standard library, shellcheck, QEMU, and what builds the QEMU of decision D67. A new tool needs a decision record.
- Odo is under MIT too, since its version 0.1.42. Follow Odo's style, and copy none of
  its code.

## Gates

- A gate reads code or a tool's output, never comments or Markdown. It fails when it
  cannot classify what it reads.
- Every gate has a planted fault in `scripts/test_gates.py`. Break what the gate checks
  and confirm that it fails.

## Working rules

- **No speed claim without a measurement,** and never present an instruction count as a
  time.
- If a real program needs a section that is both writable and executable, report which
  one and ask. Do not relax the rule.
- Names describe what a thing is. Step numbers appear only in documents and commits.
- Something left for later is a row in `planning/PLAN.md`, never a comment in the source.
- Remove retired code in the change that replaces it.
- Every file starts with an `SPDX-License-Identifier: MIT` line.
- When behavior, a promise or status changes, update the documents in the same pull
  request.
- Every pull request after the first raises the version, in `lakefile.toml`, this file,
  `README.md` and `rust/Cargo.toml`. That changes the image, so `image.sha256` is written again.
- Steps of the plan run in order. A step starts when the one before it is merged.

## Links and vulnerabilities

Never put a `claude.ai/code/session_*` link in a commit, pull request or document. This
overrides any tool's default. Cite a document, pull request or commit instead.

If you find a possible vulnerability here, in Odo, Cada or seLe4n, stop and tell the
maintainer. Do not fix it silently. See `SECURITY.md`.
