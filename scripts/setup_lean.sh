#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
#
# Installs the Lean toolchain that `lean-toolchain` pins, from its GitHub release,
# after checking the archive's SHA-256. It does not use `elan`, whose release host
# some sandboxes cannot reach. The same method as Cada's script of this name.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
pin="$(tr -d '\r\n' <"${root}/lean-toolchain")"
if [ "${pin}" != "leanprover/lean4:v4.28.0" ]; then
  echo "error: no checksum is recorded for ${pin}" >&2
  exit 1
fi
case "$(uname -m)" in
  x86_64 | amd64)
    archive="lean-4.28.0-linux"
    sum="ceb3a3f844f7aebf63245e2b51c28d5b0ed38942c19f93cf3febd520302160bd"
    ;;
  aarch64 | arm64)
    archive="lean-4.28.0-linux_aarch64"
    sum="c865801261c747d4f15d08beca9abc20aca907904abbb284de25a37f4b4558bc"
    ;;
  *)
    echo "error: unsupported architecture $(uname -m)" >&2
    exit 1
    ;;
esac

home="${ELAN_HOME:-${HOME}/.elan}"
toolchain="${home}/toolchains/leanprover-lean4-v4.28.0"
if [ ! -x "${toolchain}/bin/lean" ]; then
  command -v zstd >/dev/null || { echo "error: zstd is needed to unpack Lean" >&2; exit 1; }
  work="$(mktemp -d)"
  trap 'rm -rf "${work}"' EXIT
  curl -fsSL -o "${work}/lean.tar.zst" \
    "https://github.com/leanprover/lean4/releases/download/v4.28.0/${archive}.tar.zst"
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
