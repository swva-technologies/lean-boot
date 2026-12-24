// SPDX-License-Identifier: MIT
//! Links the memory map.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "MemoryMap",
        calls: &[
            (
                "lean_boot_memory_start",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_add",
                "(w: u64, start: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_take",
                "(w: u64, start: u64, length: u64, kind: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_allocate_pages",
                "(w: u64, kind: u64, mode: u64, address: u64, count: u64, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_free_pages",
                "(w: u64, address: u64, count: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_allocate_pool",
                "(w: u64, kind: u64, bytes: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_free_pool",
                "(w: u64, address: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_exit",
                "(w: u64, key: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_memory_entry",
                "(w: u64, i: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
