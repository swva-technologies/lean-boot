// SPDX-License-Identifier: MIT
//! Variables that a disk of their own keeps over a restart: the form that they have there.
//!
//! The answers come from Lean code, `LeanBoot.SavedVariables.Impl`, that `build.rs` compiles and
//! links. [`load`] and [`save`] make the calls in the order that `LeanBoot.Core.SavedVariables.load`
//! and `save` describe, and those are proved to keep every promise of
//! `LeanBoot.SavedVariables.Promise`: a restart finds what was saved last, and a save that is cut
//! off changes nothing. This crate reads and writes no disk.

#![no_std]
#![allow(unsafe_code)]

// The core calls the function that this crate links.
use lean_boot_crc32 as _;
use lean_boot_variables::{Store, Variable};

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words that the core works in when it is not about a store.
const OWN: usize = 32;
/// Words of a store before those that are on a disk.
pub const BEFORE: usize = 29;

/// What a disk for variables starts with: `lean-boot values` and the number 1. After it come zeros.
pub const MARK: [u8; 24] = *b"lean-boot values\x01\0\0\0\0\0\0\0";

/// What the start of a disk says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// It has the mark.
    Ours,
    /// There are zeros only.
    Blank,
    /// There is something else, which is left alone.
    Foreign,
}

/// Where the next copy goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Place {
    /// Whether it is the second of the two places.
    pub second: bool,
    /// The number of the copy.
    pub number: u64,
}

/// The bytes of some words, as they lie in memory and on a disk.
#[must_use]
pub fn bytes_mut(words: &mut [u64]) -> &mut [u8] {
    const {
        assert!(cfg!(target_endian = "little"));
    }
    let length = size_of_val(words);
    // SAFETY: so many bytes are in the words, any bytes make words, and the words are borrowed for
    // as long as the bytes are.
    unsafe { core::slice::from_raw_parts_mut(words.as_mut_ptr().cast(), length) }
}

/// The most words of a copy, for a store of `words` words.
#[must_use]
pub const fn most(words: usize) -> usize {
    let room = words.saturating_sub(OWN);
    room.saturating_sub(room / 3)
        .saturating_add(OWN.saturating_sub(BEFORE))
}

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core loads only from the bytes it is given and touches only the `W` words, of which there are
// 32 or more, and any of its calls may be made on any words. All that is proved in Lean. It keeps no
// pointer, and nobody else can reach the words meanwhile.

/// What the start of a disk says.
#[must_use]
pub fn kind(start: &[u8]) -> Kind {
    let mut words = [0; OWN];
    let (n, p) = (start.len() as u64, words.as_mut_ptr());
    // SAFETY: the words are the core's alone, as said above.
    unsafe { linked::lean_boot_saved_kind(n, OWN as u64, start.as_ptr(), p) };
    match words {
        [1, ..] => Kind::Ours,
        [2, ..] => Kind::Blank,
        _ => Kind::Foreign,
    }
}

/// Whether the copy with the first of two numbers is the newer one.
#[must_use]
pub fn newer(first: u64, second: u64) -> bool {
    let mut words = [0; OWN];
    let [a, b, ..] = &mut words;
    (*a, *b) = (first, second);
    // SAFETY: the words are the core's alone, as said above.
    unsafe { linked::lean_boot_saved_newer(OWN as u64, words.as_mut_ptr()) };
    let [answer, ..] = words;
    answer == 1
}

/// Whether the words behind the first 29, which may hold anything, are a good copy, and its number.
/// If so, the words are a store with its variables.
pub fn check<const W: usize>(words: &mut [u64; W]) -> Option<(u64, &mut Store<W>)> {
    const {
        assert!(OWN <= W && W < 1 << 56);
    }
    // SAFETY: the words are the core's alone, as said above.
    unsafe { linked::lean_boot_saved_check(W as u64, words.as_mut_ptr()) };
    let (good, number) = (words.first() == Some(&1), words.get(30).copied());
    good.then(|| number.map(|number| (number, Store::within(words))))?
}

/// Makes a copy of a store, and gives its words.
pub fn stamp<const W: usize>(store: &mut Store<W>, number: u64) -> &[u64] {
    let words = store.words();
    // SAFETY: the words are the core's alone, as said above.
    unsafe { linked::lean_boot_saved_stamp(W as u64, number, words.as_mut_ptr()) };
    let used = words.get(31).map_or(0, |used| *used);
    let used = usize::try_from(used).unwrap_or(0);
    words.get(BEFORE..OWN.saturating_add(used)).unwrap_or(&[])
}

/// The first variable from a place on that is kept on a disk, and the place after it. The first
/// place is 0. With `all`, variables count that only programs before the operating system can read.
pub fn next<const W: usize>(
    store: &mut Store<W>,
    all: bool,
    from: u64,
) -> Option<(Variable<'_>, u64)> {
    let words = store.words();
    // SAFETY: the words are the core's alone, as said above.
    unsafe { linked::lean_boot_saved_next(W as u64, all.into(), from, words.as_mut_ptr()) };
    let (found, after) = (words.get(4) == Some(&1), words.get(6).copied());
    found.then(|| after.map(|after| (store.found(), after)))?
}

/// Writes to a store each variable of another that is kept on a disk.
fn carry<const W: usize>(from: &mut Store<W>, to: &mut Store<W>, all: bool) {
    let mut place = 0;
    // A variable takes a word or more, so this ends.
    for _ in OWN..=W {
        let Some((it, after)) = next(from, all, place) else {
            return;
        };
        let (name, data) = (it.name().as_slice(), it.data().as_slice());
        // There is room for it, by the proof.
        let _ = to.set(it.vendor(), name, it.attributes(), data, false);
        place = after;
    }
}

/// Fills a store with the variables of a disk, and says where the next copy goes.
///
/// `numbers` are those of the two copies, their second words. `read` reads the first or the second
/// copy into words that are 0. It is called for the one that seems newer, and for the other one if
/// that is not good.
///
/// # Errors
///
/// What `read` fails with. The store is empty then.
pub fn load<const W: usize, E>(
    [first, second]: [u64; 2],
    mut read: impl FnMut(bool, &mut [u64]) -> Result<(), E>,
    buffer: &mut [u64; W],
    store: &mut Store<W>,
    all: bool,
) -> Result<Place, E> {
    store.start();
    let first = newer(first, second);
    for second in [!first, first] {
        buffer.fill(0);
        read(second, buffer.get_mut(BEFORE..).unwrap_or_default())?;
        if let Some((number, copy)) = check(buffer) {
            carry(copy, store, all);
            return Ok(Place {
                second: !second,
                number: number.wrapping_add(1),
            });
        }
    }
    Ok(Place {
        second: false,
        number: 1,
    })
}

/// Makes the copy of a store that goes to a place: its words, and where the one after it goes.
pub fn save<'b, const W: usize>(
    place: Place,
    store: &mut Store<W>,
    buffer: &'b mut [u64; W],
    all: bool,
) -> (&'b [u64], Place) {
    let copy = Store::within(buffer);
    copy.start();
    carry(store, copy, all);
    let after = Place {
        second: !place.second,
        number: place.number.wrapping_add(1),
    };
    (stamp(copy, place.number), after)
}
