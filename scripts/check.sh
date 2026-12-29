#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Everything CI runs. With names of parts, only those: CI runs each in a job of its own.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
export PATH="${ELAN_HOME:-${HOME}/.elan}/bin:${PATH}"

code() {
  python3 scripts/hygiene.py
  shellcheck scripts/*.sh
  lake build
  # Again on its own: a cached build does not notice a file that nothing imports.
  lake env lean lean/LeanBootAudit/Audit.lean

  local target=aarch64-unknown-none-softfloat
  (
    cd rust # where `rust-toolchain.toml` applies
    cargo fmt --check
    cargo clippy --locked --all-targets -- -D warnings
    # The UEFI program has a target of its own.
    firmware=(--locked --workspace --exclude lean-boot-guest --target "${target}")
    cargo clippy "${firmware[@]}" -- -D warnings
    cargo clippy "${firmware[@]}" --features lean-boot/planted-faults,lean-boot/counted -- -D warnings
    cargo clippy --locked -p lean-boot-guest --target aarch64-unknown-uefi -- -D warnings
    cargo test --locked
    # The cores against their specifications, on the host.
    cargo run --locked -p lean-boot-test
  )
  python3 scripts/check_dependencies.py
  python3 scripts/check_unsafe.py
  python3 scripts/check_memory.py
  python3 scripts/check_image.py
}

firmware() {
  python3 scripts/test_firmware.py
}

# One share of the planted faults, such as 1/4, or all of them.
gates() {
  # Each copy of the tree begins with what this has built.
  lake build
  python3 scripts/test_gates.py "$@"
}

reproduce() {
  python3 scripts/reproduce.py
}

# The script that signs and the linked core, against NIST's test vectors.
signatures() {
  python3 scripts/signature_vectors.py
}

hostile() {
  python3 scripts/test_hostile.py
}

distributions() {
  python3 scripts/distributions.py
  python3 scripts/measure.py --budgets
}

# The distributions again, on a machine that confines its devices as Odo does.
confined() {
  python3 scripts/distributions.py --confined
}

if (($# == 0)); then
  set -- code signatures firmware hostile reproduce gates distributions confined
fi
for part in "$@"; do
  case "${part}" in
    code | signatures | firmware | hostile | reproduce | gates | distributions | confined) "${part}" ;;
    gates-*) gates --share "${part#gates-}" ;;
    *)
      echo "there is no part ${part}" >&2
      exit 1
      ;;
  esac
done
