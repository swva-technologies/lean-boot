// SPDX-License-Identifier: MIT
//! Links the CRC-32.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Crc32",
        calls: &[(
            "lean_boot_crc32_update",
            "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
        )],
    }
    .link()
}
