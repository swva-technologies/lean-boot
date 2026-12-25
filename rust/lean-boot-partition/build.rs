// SPDX-License-Identifier: MIT
//! Links the reader of partition tables.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Partition",
        calls: &[
            (
                "lean_boot_gpt_size",
                "(n: u64, w: u64, block: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_gpt_header",
                "(n: u64, w: u64, blocks: u64, lba: u64, sum: u64, block: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_gpt_entries",
                "(n: u64, w: u64, sum: u64, entries: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_mbr",
                "(n: u64, w: u64, blocks: u64, block: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
        ],
    }
    .link()
}
