// SPDX-License-Identifier: MIT
//! Links the store of variables.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Variables",
        calls: &[
            (
                "lean_boot_variables_start",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_variables_set",
                "(n: u64, d: u64, w: u64, a: u64, b: u64, attributes: u64, more: u64, \
                 name: *const u8, data: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                 lean_object *, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_variables_find",
                "(n: u64, w: u64, a: u64, b: u64, name: *const u8, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_variables_next",
                "(n: u64, w: u64, a: u64, b: u64, name: *const u8, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_variables_close",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
