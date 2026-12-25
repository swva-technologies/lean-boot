// SPDX-License-Identifier: MIT
//! Links the calendar.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Clock",
        calls: &[
            (
                "lean_boot_clock_date",
                "(w: u64, seconds: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_clock_count",
                "(w: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
