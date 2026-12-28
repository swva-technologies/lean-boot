// SPDX-License-Identifier: MIT
//! Links the format of variables on a disk.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "SavedVariables",
        calls: &[
            (
                "lean_boot_saved_kind",
                "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_saved_stamp",
                "(w: u64, number: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_saved_check",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_saved_newer",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_saved_next",
                "(w: u64, all: u64, from: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link_with(&["Crc32"])
}
