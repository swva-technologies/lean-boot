// SPDX-License-Identifier: MIT
//! Links the device tree reader.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "DeviceTree",
        calls: &[
            (
                "lean_boot_tree_size",
                "(first: u64) -> u64",
                "uint64_t(uint64_t)",
            ),
            (
                "lean_boot_tree_read",
                "(n: u64, w: u64, tree: *const u8, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, lean_object *, lean_object *)",
            ),
        ],
    }
    .link()
}
