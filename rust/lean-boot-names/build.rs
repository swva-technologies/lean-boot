// SPDX-License-Identifier: MIT
//! Links the reader of directories.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Names",
        calls: &[
            (
                "lean_boot_names_next",
                "(n: u64, w: u64, wide: u64, label: u64, from: u64, directory: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_names_same",
                "(w: u64, count: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
