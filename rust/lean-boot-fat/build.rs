// SPDX-License-Identifier: MIT
//! Links the reader of FAT volumes.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Fat",
        calls: &[
            (
                "lean_boot_fat_open",
                "(n: u64, w: u64, blocks: u64, sector: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_fat_file",
                "(w: u64, first: u64, size: u64, index: u64, cluster: u64, offset: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_fat_directory",
                "(w: u64, first: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_fat_follow",
                "(n: u64, w: u64, number: u64, table: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
        ],
    }
    .link()
}
