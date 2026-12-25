// SPDX-License-Identifier: MIT
//! Links the choice of what to boot.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "BootOrder",
        calls: &[(
            "lean_boot_boot_attempt",
            "(n: u64, d: u64, w: u64, disks: u64, i: u64, next: *const u8, \
                 order: *const u8, words: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, \
                 lean_object *, lean_object *)",
        )],
    }
    .link()
}
