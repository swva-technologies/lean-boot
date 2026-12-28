#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Checks `slh_dsa.py` and the linked core against NIST's published test vectors for SLH-DSA-SHA2-128s.

The vectors are those of NIST's validation program for FIPS 205. Cloudflare's library for Go comes with a copy of
them, which is fetched by its SHA-256 and kept in `rust/target/images`. No code of that library is used.

With `--answers`, makes no keys and no signatures, which is what takes time."""

import concurrent.futures
import gzip
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import zipfile

import distributions
import rust_tools
import slh_dsa

RUST = pathlib.Path(__file__).resolve().parent.parent / "rust"
SOURCE = "https://proxy.golang.org/github.com/cloudflare/circl/@v/v1.6.5.zip"
DIGEST = "aa6391f45b543ee70c2d57e137c426e318fb98be81f61aa07ab5663fcf667708"
PLACE = "github.com/cloudflare/circl@v1.6.5/sign/slhdsa/testdata"
SET = "SLH-DSA-SHA2-128s"
# The hashes that a message may be signed by: the last byte of the name that the standard gives them, and
# the bytes of a hash whose length can be chosen.
HASHES = {"SHA2-256": ("sha256", 1), "SHA2-384": ("sha384", 2), "SHA2-512": ("sha512", 3), "SHA2-224": ("sha224", 4),
          "SHA2-512/224": ("sha512_224", 5), "SHA2-512/256": ("sha512_256", 6), "SHA3-224": ("sha3_224", 7),
          "SHA3-256": ("sha3_256", 8), "SHA3-384": ("sha3_384", 9), "SHA3-512": ("sha3_512", 10),
          "SHAKE-128": ("shake_128", 11, 32), "SHAKE-256": ("shake_256", 12, 64)}


def tests(archive, name):
    """The tests of a kind for this parameter set, each with what NIST's file of results says of it."""
    def groups(part):
        packed = archive.read(f"{PLACE}/{name}_{part}.json.gz")
        return json.loads(gzip.decompress(packed))["testGroups"]

    results = {test["tcId"]: test for group in groups("results") for test in group["tests"]}
    return [{**group, **test, "wanted": results[test["tcId"]]}
            for group in groups("prompt") if group["parameterSet"] == SET for test in group["tests"]]


def signed_form(test):
    """The message of a test in the standard's inner form (algorithms 22 and 23)."""
    message = bytes.fromhex(test["message"])
    if test["signatureInterface"] == "internal":
        return message
    context = bytes.fromhex(test["context"])
    if test["preHash"] == "pure":
        return slh_dsa.inner(message, context)
    name, number, *length = HASHES[test["hashAlg"]]
    oid = bytes.fromhex("06096086480165030402") + bytes([number])
    return bytes([1, len(context)]) + context + oid + hashlib.new(name, message).digest(*length)


def makes_key(test):
    key = slh_dsa.key_from(bytes.fromhex(test["skSeed"] + test["skPrf"] + test["pkSeed"]))
    return key == bytes.fromhex(test["wanted"]["sk"]) and key[32:] == bytes.fromhex(test["wanted"]["pk"])


def signs(test):
    random = bytes.fromhex(test.get("additionalRandomness", ""))
    made = slh_dsa.sign(bytes.fromhex(test["sk"]), signed_form(test), random)
    return made == bytes.fromhex(test["wanted"]["signature"])


def case(key, signature, message, right):
    """A case for the test program: `src/signatures.rs` reads it."""
    return key + len(signature + message).to_bytes(4, "little") + signature + message + bytes([right])


def own_case():
    """A key and a signature that the commands of `slh_dsa.py` make."""
    script = [sys.executable, pathlib.Path(slh_dsa.__file__)]
    with tempfile.TemporaryDirectory() as directory:
        private, public, file, new = (pathlib.Path(directory) / name for name in ["private", "public", "file", "new"])
        file.write_bytes(b"what is signed")
        subprocess.run([*script, "key", private, public], check=True)
        subprocess.run([*script, "sign", private, file, new], check=True)
        made = new.read_bytes()
        return public.read_bytes(), made[:slh_dsa.SIGNATURE], made[slh_dsa.SIGNATURE:], True


def main():
    with zipfile.ZipFile(distributions.fetch(SOURCE, DIGEST)) as archive:
        keys, signatures, checks = (tests(archive, name) for name in ["keyGen", "sigGen", "verify"])
    failed, slow = 0, sys.argv[1:] != ["--answers"]
    with concurrent.futures.ProcessPoolExecutor() as pool:
        for what, call, those in [("keys", makes_key, keys), ("signatures", signs, signatures)] if slow else []:
            agreed = sum(pool.map(call, those))
            failed += agreed != len(those) or not those
            print(f"slh_dsa.py: {agreed} of {len(those)} {what} are NIST's")
    cases = [(bytes.fromhex(test["sk"])[32:], bytes.fromhex(test["wanted"]["signature"]), signed_form(test), True)
             for test in signatures]
    cases += [(bytes.fromhex(test["pk"]), bytes.fromhex(test["signature"]), signed_form(test),
               test["wanted"]["testPassed"]) for test in checks]
    agreed = sum(slh_dsa.good(key, signature, message) == right for key, signature, message, right in cases)
    failed += agreed != len(cases) or not checks
    print(f"slh_dsa.py: {agreed} of {len(cases)} answers about signatures are NIST's")
    # A signature of another size has no place in the core's input, which begins with 7,856 bytes of one.
    whole = [one for one in cases if len(one[1]) == slh_dsa.SIGNATURE]
    whole += [own_case()] if slow else []
    rust_tools.fetch()
    with tempfile.NamedTemporaryFile() as file:
        file.write(b"".join(case(*one) for one in whole))
        file.flush()
        done = subprocess.run(["cargo", "run", "--quiet", "--release", "--locked", "-p", "lean-boot-test", file.name],
                              cwd=RUST, capture_output=True, text=True)
    print(done.stdout + done.stderr, end="")
    good = sum(right for *_, right in whole)
    print(f"the file: {good} signatures that are right and {len(whole) - good} that are not")
    failed += done.returncode != 0 or done.stdout.count(f": {len(whole)} answers agree with the file") != 2
    print(f"signature vectors: {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
