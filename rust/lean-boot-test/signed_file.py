#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Writes a public key, a signature and what it signs, in the standard's inner form. The key and the signature
come from `scripts/slh_dsa.py`, and are the same each time. `SignatureVectors.lean` and `src/signatures.rs` read
them."""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
import slh_dsa  # noqa: E402

key = slh_dsa.key_from(bytes(range(48)))
message = slh_dsa.inner(b"A list of programs that may start")
pathlib.Path(sys.argv[1]).write_bytes(key[32:] + slh_dsa.sign(key, message) + message)
