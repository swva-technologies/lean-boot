<!-- SPDX-License-Identifier: MIT -->
# lean-boot

A small UEFI firmware for the guests of
[Odo](https://github.com/swva-technologies/odo), a virtual machine monitor for the
seLe4n microkernel. It finds a boot loader on the guest's disk and starts it, so that
stock arm64 Linux images boot unchanged.

It runs inside the guest, as an ordinary guest program at EL1. Every decision it takes
on data from a disk, a device, the device tree or a variable is made by a core written
and proved in Lean 4, compiled to C and linked into Rust. It does not boot the
Raspberry Pi 5, seLe4n or Odo.

| Attribute | Value |
|-----------|-------|
| Version | `0.14.2` |
| Status | steps 1 to 9 of 11 are done. Steps 10 and 11, Secure Boot and persistent variables, are [designed](planning/SECURE_BOOT_AND_VARIABLES.md). Of step 10, Secure Boot is built: `scripts/secure_boot.py` makes an image that starts only the programs that are named, and signs lists of more programs that the image then takes from the guest's disk. Of step 11, the firmware keeps variables over a restart on a disk of their own, if it has one. What it saves is what changes before the operating system runs; saving while that runs comes next. Unmodified cloud images of Debian 13, Ubuntu 24.04 and Fedora 45 start through shim and GRUB to a login prompt, on QEMU, also with devices that are confined to a pool or a window. Not run on Odo or on hardware yet. A Linux kernel also starts by its EFI stub. The promises of every core are proved. [`HANDBACK.md`](docs/HANDBACK.md) has what Odo needs, and what is trusted |
| Target | AArch64 at EL1, GICv2, virtio-mmio, described by a device tree |
| Specifications | UEFI 2.11, reduced to EBBR 2.4.0; the differences are listed |
| License | MIT |

## Where to start

- [`lean/LeanBoot/Promises/Spec.lean`](lean/LeanBoot/Promises/Spec.lean): every theorem the
  project exists to prove, as a statement that can be read without a proof.
  [`Promises/Theorems.lean`](lean/LeanBoot/Promises/Theorems.lean) lists those that are proved.
- [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md): who the attackers are, what is
  proved against them, what is trusted, and where the proofs stop.
- [`docs/PLATFORM_CONTRACT.md`](docs/PLATFORM_CONTRACT.md): the exact machine the
  firmware needs, and where Odo's specifications are silent or disagree.
- [`docs/SERVICES.md`](docs/SERVICES.md): every UEFI service and protocol, and whether
  it is there.
- [`docs/HANDBACK.md`](docs/HANDBACK.md): what Odo pins and builds, the theorem names, and
  everything that is trusted or unproved.
- [`docs/MEASUREMENTS.md`](docs/MEASUREMENTS.md): instructions, sizes and proof effort.
- [`docs/DECISIONS.md`](docs/DECISIONS.md): what was decided, and what is open.
- [`planning/PLAN.md`](planning/PLAN.md): the order of work.

## How the Lean files are laid out

`lean/LeanBoot/` has one directory for each unit, a thing that is specified, such as `Fat` or `Loader`. A unit has
up to four files:

| File | Holds | May import |
|---|---|---|
| `Spec.lean` | definitions and statements: what the code must do | `Spec` |
| `Impl.lean` | the code that is compiled and linked | `Spec`, `Impl`, `Refinement` |
| `Refinement.lean` | the proof that the code does what `Spec.lean` says | `Spec`, `Impl`, `Refinement` |
| `Theorems.lean` | everything else that is proved, the promises above all | anything |

To know what a core does, its `Spec.lean` is enough. `Memory`, `Rows` and `Text` are what the cores share, and have no
specification of their own. `lean/LeanBootAudit/` has the audits that hold the layout.

The heap for small blocks of memory is [Cada](https://github.com/swva-technologies/cada)'s, which is proved there in the same way.
SHA-256's specification and the function that works on a block are from
[Lean-sha256](https://github.com/swva-technologies/lean-sha256), which Odo uses too.
Lake fetches the one commit of each that `lakefile.toml` names. Run `lake build` before Cargo by hand, since Cargo finds
Cada's crates in what Lake fetched.

## Check it

```sh
scripts/setup_lean.sh   # installs the pinned Lean toolchain
scripts/check.sh        # everything CI runs
```

It needs Git, Python 3.11 or later, `curl`, `zstd`, `shellcheck`, `qemu-system-aarch64` and
`rustup`, which installs the Rust toolchain that `rust/rust-toolchain.toml` names. The part `confined` builds a QEMU of its own,
with `meson`, `ninja` and the headers that [`ci.yml`](.github/workflows/ci.yml) installs.

To see the firmware start:

```sh
python3 scripts/check_image.py   # builds rust/target/firmware/…/release/lean-boot.img
qemu-system-aarch64 -M virt,gic-version=2 -cpu cortex-a76 -m 1G -nographic \
  -global virtio-mmio.force-legacy=false \
  -kernel rust/target/firmware/aarch64-unknown-none-softfloat/release/lean-boot.img
```
