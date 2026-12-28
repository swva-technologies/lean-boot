// SPDX-License-Identifier: MIT
//! The linked calls, on plain numbers. `LeanBoot.Devices.Spec` says what each answers.

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Makes a safe function of each linked call.
macro_rules! safe {
    ($($name:ident = $linked:ident($($number:ident),*);)*) => {
        $(
            #[doc = concat!("`", stringify!($linked), "`.")]
            #[must_use]
            pub fn $name($($number: u64),*) -> u64 {
                // SAFETY: the call takes numbers, whatever they are, and touches no memory.
                unsafe { linked::$linked($($number),*) }
            }
        )*
    };
}

safe! {
    kind = lean_boot_device_kind(id, magic, version);
    features = lean_boot_device_features(kind, offered);
    block_size = lean_boot_disk_block_size(features, stated);
    blocks = lean_boot_disk_blocks(size, sectors);
    largest = lean_boot_disk_largest(size, features, room, most);
    refusal = lean_boot_disk_refusal(blocks, size, first, length);
    sector = lean_boot_disk_sector(size, first, done);
    piece = lean_boot_disk_piece(largest, left);
    whole = lean_boot_device_whole(writable, length, status);
    inside = lean_boot_area_inside(at, size, start, length);
    page_from = lean_boot_area_page_from(at);
    beside = lean_boot_area_beside(at, size, start, length);
    framed = lean_boot_area_framed(start, length);
    key = lean_boot_key_take(state, byte);
    quiet = lean_boot_key_quiet(state);
}
