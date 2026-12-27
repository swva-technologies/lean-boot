// SPDX-License-Identifier: MIT
//! Links the SHA-256.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Sha256",
        calls: &[
            (
                "lean_boot_sha256_start",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_sha256_update",
                "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_sha256_finish",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
