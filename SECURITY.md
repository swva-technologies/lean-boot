<!-- SPDX-License-Identifier: MIT -->
# Security policy

lean-boot reads disks and talks to devices that an attacker may control, before the
guest's operating system runs. [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) says
what it defends and where that stops.

## Reporting a vulnerability

Please do not open a public issue. Use GitHub's "Report a vulnerability" on this
repository. Include the commit, a description, and a reproducer if you have one.

## In scope

- A disk, device tree, device answer or variable that makes the firmware write
  outside its own buffers, run code it should not, or never finish.
- A promise in `lean/LeanBoot/Promises/Spec.lean` that does not mean what its comment
  says, or that holds only because its conditions cannot be met.
- A way past a gate: an axiom, a `sorry`, an outside dependency or `unsafe` code that
  it does not catch.
- A weakness in the build or CI.

What a UEFI program does after the firmware started it is not a flaw in the
firmware: it runs at the same privilege.

## Supported versions

Only the latest version and `main`.
