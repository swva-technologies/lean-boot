// SPDX-License-Identifier: MIT
//! Links the table of handles.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Handles",
        calls: &[
            (
                "lean_boot_handles_start",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
            (
                "lean_boot_handles_create",
                "(w: u64, a: u64, b: u64, interface: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_handles_install",
                "(w: u64, handle: u64, a: u64, b: u64, interface: u64, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_handles_uninstall",
                "(w: u64, handle: u64, a: u64, b: u64, interface: u64, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_handles_replace",
                "(w: u64, handle: u64, a: u64, b: u64, old: u64, new: u64, words: *mut u64) \
                 -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                 lean_object *)",
            ),
            (
                "lean_boot_handles_find",
                "(w: u64, handle: u64, a: u64, b: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
