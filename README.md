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
| Version | `0.1.0` |
| Status | step 1 of 9: rules, plan and the statements to prove. **There is no firmware yet and nothing is proved** |
| Target | AArch64 at EL1, GICv2, virtio-mmio, described by a device tree |
| Specifications | UEFI 2.11, reduced to EBBR 2.4.0; the differences are listed |
| License | MIT |

## Where to start

- [`lean/LeanBoot/Promises.lean`](lean/LeanBoot/Promises.lean): every theorem the
  project exists to prove, as a statement that can be read without a proof.
- [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md): who the attackers are, what is
  proved against them, what is trusted, and where the proofs stop.
- [`docs/PLATFORM_CONTRACT.md`](docs/PLATFORM_CONTRACT.md): the exact machine the
  firmware needs, and where Odo's specifications are silent or disagree.
- [`docs/SERVICES.md`](docs/SERVICES.md): every UEFI service and protocol, and whether
  it is there.
- [`docs/DECISIONS.md`](docs/DECISIONS.md): what was decided, and what is open.
- [`planning/PLAN.md`](planning/PLAN.md): the order of work.

## Check it

```sh
scripts/setup_lean.sh   # installs the pinned Lean toolchain
scripts/check.sh        # everything CI runs
```

It needs Git, Python 3.11 or later, `curl`, `zstd` and `shellcheck`.
