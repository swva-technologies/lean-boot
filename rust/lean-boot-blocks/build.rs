// SPDX-License-Identifier: MIT
//! Links the choice of an allocator.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "SmallBlocks",
        calls: &[
            (
                "lean_boot_blocks_shares",
                "(kind: u64, bytes: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_blocks_offset",
                "(base: u64, address: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
        ],
    }
    .link()
}
