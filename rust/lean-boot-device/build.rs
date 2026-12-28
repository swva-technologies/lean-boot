// SPDX-License-Identifier: MIT
//! Links the decisions on what devices say. All take and give numbers.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Devices",
        calls: &[
            (
                "lean_boot_device_kind",
                "(id: u64, magic: u64, version: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_device_features",
                "(kind: u64, offered: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_block_size",
                "(features: u64, stated: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_blocks",
                "(size: u64, sectors: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_largest",
                "(size: u64, features: u64, room: u64, most: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_refusal",
                "(blocks: u64, size: u64, first: u64, length: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_sector",
                "(size: u64, first: u64, done: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_disk_piece",
                "(largest: u64, left: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_device_whole",
                "(writable: u64, length: u64, status: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_area_inside",
                "(at: u64, size: u64, start: u64, length: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_area_page_from",
                "(at: u64) -> u64",
                "uint64_t(uint64_t)",
            ),
            (
                "lean_boot_area_beside",
                "(at: u64, size: u64, start: u64, length: u64) -> u64",
                "uint64_t(uint64_t, uint64_t, uint64_t, uint64_t)",
            ),
            (
                "lean_boot_area_framed",
                "(start: u64, length: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_key_take",
                "(state: u64, byte: u64) -> u64",
                "uint64_t(uint64_t, uint64_t)",
            ),
            (
                "lean_boot_key_quiet",
                "(state: u64) -> u64",
                "uint64_t(uint64_t)",
            ),
        ],
    }
    .link()
}
