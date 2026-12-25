// SPDX-License-Identifier: MIT
//! Links the page mapping core.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Mapping",
        calls: &[
            (
                "lean_boot_mapping_start",
                "(w: u64, base: u64, code: u64, constants: u64, data: u64, guard: u64, stack: u64, last: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_ram",
                "(w: u64, start: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_hide",
                "(w: u64, start: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_place",
                "(w: u64, start: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_device",
                "(w: u64, start: u64, length: u64, least: u64, align: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_apart",
                "(w: u64, start: u64, length: u64, least: u64, align: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_divide",
                "(w: u64, start: u64, pages: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_permit",
                "(w: u64, start: u64, pages: u64, access: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_mapping_usable",
                "(w: u64, start: u64, length: u64, need: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
