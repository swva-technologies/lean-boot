#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Installs the Lean toolchain that `lean-toolchain` pins, from its GitHub release,
# after checking the archive's SHA-256. It does not use `elan`, whose release host
# some sandboxes cannot reach. The same method as Cada's script of this name.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
pin="$(tr -d '\r\n' <"${root}/lean-toolchain")"
if [ "${pin}" != "leanprover/lean4:v4.37.1" ]; then
  echo "error: no checksum is recorded for ${pin}" >&2
  exit 1
fi
case "$(uname -m)" in
  x86_64 | amd64)
    archive="lean-4.37.1-linux"
    sum="dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1"
    ;;
  aarch64 | arm64)
    archive="lean-4.37.1-linux_aarch64"
    sum="58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f"
    ;;
  *)
    echo "error: unsupported architecture $(uname -m)" >&2
    exit 1
    ;;
esac

home="${ELAN_HOME:-${HOME}/.elan}"
toolchain="${home}/toolchains/leanprover-lean4-v4.37.1"
if [ ! -x "${toolchain}/bin/lean" ]; then
  command -v zstd >/dev/null || { echo "error: zstd is needed to unpack Lean" >&2; exit 1; }
  work="$(mktemp -d)"
  trap 'rm -rf "${work}"' EXIT
  curl -fsSL -o "${work}/lean.tar.zst" \
    "https://github.com/leanprover/lean4/releases/download/v4.37.1/${archive}.tar.zst"
  echo "${sum}  ${work}/lean.tar.zst" | sha256sum --check --quiet
  zstd -dqf "${work}/lean.tar.zst" -o "${work}/lean.tar"
  tar -xf "${work}/lean.tar" -C "${work}"
  mkdir -p "${home}/toolchains"
  mv "${work}/${archive}" "${toolchain}"
fi

mkdir -p "${home}/bin"
for tool in lean lake; do
  ln -sf "${toolchain}/bin/${tool}" "${home}/bin/${tool}"
done
if [ -n "${GITHUB_PATH:-}" ]; then
  echo "${home}/bin" >>"${GITHUB_PATH}"
fi
"${home}/bin/lean" --version
echo "Lean is in ${home}/bin; put that on PATH."
