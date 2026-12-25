// SPDX-License-Identifier: MIT
//! Links the reader of lists of packages.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Hii",
        calls: &[
            (
                "lean_boot_hii_good",
                "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_package",
                "(n: u64, w: u64, place: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_typed",
                "(n: u64, w: u64, kind: u64, low: u64, high: u64, place: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_strings",
                "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_named",
                "(n: u64, w: u64, number: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_string",
                "(n: u64, w: u64, number: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_font",
                "(n: u64, w: u64, place: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_face",
                "(n: u64, w: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
            (
                "lean_boot_hii_layout",
                "(n: u64, w: u64, i: u64, place: u64, bytes: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
        ],
    }
    .link()
}
