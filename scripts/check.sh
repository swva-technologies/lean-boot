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
python3 scripts/test_gates.py
