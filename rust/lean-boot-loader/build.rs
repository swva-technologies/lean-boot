// SPDX-License-Identifier: MIT
//! Links the program loader.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    const CALL: &str = "(n: u64, w: u64, file: *const u8, words: *mut u64) -> *mut u64";
    const MADE: &str = "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)";
    core::Core {
        module: "Loader",
        calls: &[
            ("lean_boot_loader_open", CALL, MADE),
            ("lean_boot_loader_next", CALL, MADE),
        ],
    }
    .link()
}
