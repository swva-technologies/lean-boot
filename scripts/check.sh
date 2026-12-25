#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Everything CI runs, in the same order.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="${ELAN_HOME:-${HOME}/.elan}/bin:${PATH}"

python3 scripts/hygiene.py
shellcheck scripts/*.sh
lake build
# Again on its own: a cached build does not notice a file that nothing imports.
lake env lean lean/LeanBootAudit/Audit.lean

target=aarch64-unknown-none-softfloat
(
  cd rust # where `rust-toolchain.toml` applies
  cargo fmt --check
  cargo clippy --locked --all-targets -- -D warnings
  # The UEFI program has a target of its own.
  firmware=(--locked --workspace --exclude lean-boot-guest --target "${target}")
  cargo clippy "${firmware[@]}" -- -D warnings
  cargo clippy "${firmware[@]}" --features lean-boot/planted-faults -- -D warnings
  cargo clippy --locked -p lean-boot-guest --target aarch64-unknown-uefi -- -D warnings
  cargo test --locked
  # The cores against their specifications, on the host.
  cargo run --locked -p lean-boot-test
)
python3 scripts/check_dependencies.py
python3 scripts/check_unsafe.py
python3 scripts/check_image.py
python3 scripts/test_firmware.py
python3 scripts/test_gates.py
