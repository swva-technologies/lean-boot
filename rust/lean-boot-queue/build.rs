// SPDX-License-Identifier: MIT
//! Links the virtio queue.

#[path = "../core-build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        module: "Virtqueue",
        calls: &[
            (
                "lean_boot_queue_start",
                "(w: u64, offered: u64, first: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_queue_submit",
                "(w: u64, n: u64, a0: u64, l0: u64, a1: u64, l1: u64, a2: u64, l2: u64, \
                 writable: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, \
                 uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
            (
                "lean_boot_queue_receive",
                "(w: u64, index: u64, descriptor: u64, length: u64, words: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, uint64_t, lean_object *)",
            ),
        ],
    }
    .link()
}
