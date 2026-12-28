// SPDX-License-Identifier: MIT
//! Variables on a simulated disk, whose power can go at any time.

extern crate std;

use std::boxed::Box;
use std::string::String;
use std::vec::Vec;
use std::{format, vec};

use lean_boot_variables::Vendor;

use super::*;

const SECTOR: usize = 512;
/// Bytes past those that the firmware may use.
const MORE: usize = 8192;

/// A disk with a cache that is lost when the power goes.
#[derive(Clone)]
struct Disk {
    /// What is there for good.
    stable: Vec<u8>,
    /// What was written since the last flush.
    pending: Vec<(usize, Vec<u8>)>,
    /// How many writes and flushes the disk still does.
    left: usize,
    writes: usize,
    flushes: usize,
}

impl Disk {
    fn new(byte: u8) -> Self {
        Self {
            stable: vec![byte; SIZE as usize + MORE],
            pending: Vec::new(),
            left: usize::MAX,
            writes: 0,
            flushes: 0,
        }
    }

    fn step(&mut self) -> Result<(), Broken> {
        self.left = self.left.checked_sub(1).ok_or(Broken)?;
        Ok(())
    }

    /// What may be on the disk after the power went: of what was not flushed, `kept` says for each
    /// sector whether it is there.
    fn cut(&self, mut kept: impl FnMut(usize) -> bool) -> Self {
        let mut disk = Self::new(0);
        disk.stable.clone_from(&self.stable);
        let mut count = 0;
        for (at, bytes) in &self.pending {
            for (i, sector) in bytes.chunks(SECTOR).enumerate() {
                if kept(count) {
                    let at = at + i * SECTOR;
                    disk.stable[at..at + SECTOR].copy_from_slice(sector);
                }
                count += 1;
            }
        }
        disk
    }
}

impl Medium for Disk {
    fn read(&mut self, at: u64, to: &mut [u8]) -> Result<(), Broken> {
        assert!(at.is_multiple_of(4096) && to.len().is_multiple_of(4096));
        assert!(at + to.len() as u64 <= SIZE);
        assert!(self.pending.is_empty());
        self.step()?;
        to.copy_from_slice(&self.stable[at as usize..][..to.len()]);
        Ok(())
    }

    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Broken> {
        assert!(at.is_multiple_of(4096) && from.len().is_multiple_of(4096));
        assert!(at + from.len() as u64 <= SIZE);
        self.pending.push((at as usize, from.to_vec()));
        self.writes += 1;
        self.step()
    }

    fn flush(&mut self) -> Result<(), Broken> {
        self.step()?;
        self.flushes += 1;
        for (at, bytes) in self.pending.drain(..) {
            self.stable[at..at + bytes.len()].copy_from_slice(&bytes);
        }
        Ok(())
    }
}

/// The firmware's side: a store, and the memory for the work.
struct Guest {
    store: Box<Store<WORDS>>,
    buffer: Box<[u64; WORDS]>,
}

/// A name and what it holds.
type Named = (String, Vec<u8>);

impl Guest {
    fn new() -> Self {
        let mut guest = Self {
            store: Box::new(Store::new()),
            // The buffer may hold anything.
            buffer: Box::new([0x5a5a_5a5a_5a5a_5a5a; WORDS]),
        };
        guest.store.start();
        guest
    }

    fn load(disk: &mut Disk, all: bool) -> (Self, Result<Saved, Unused>) {
        let mut guest = Self::new();
        guest.set("Old", 7, b"gone after this");
        let saved = Saved::load(disk, &mut guest.buffer, &mut guest.store, all);
        (guest, saved)
    }

    fn set(&mut self, name: &str, attributes: u64, data: &[u8]) {
        let name: Vec<u8> = name.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let done = self.store.set(Vendor(1, 2), &name, attributes, data, false);
        assert_eq!(done, Ok(()));
    }

    fn save(&mut self, saved: &mut Saved, disk: &mut Disk) -> Result<(), Broken> {
        saved.save(disk, &mut self.store, &mut self.buffer)
    }

    /// All variables.
    fn all(&mut self) -> Vec<Named> {
        let mut found = Vec::new();
        let (mut vendor, mut name) = (Vendor(0, 0), Vec::new());
        while let Some(Some(it)) = self.store.next(vendor, &name) {
            (vendor, name) = (it.vendor(), it.name().as_slice().to_vec());
            let text: Vec<u16> = name
                .chunks(2)
                .map(|c| u16::from_le_bytes([c[0], c[1]]))
                .collect();
            let text = String::from_utf16(&text).unwrap();
            found.push((text, it.data().as_slice().to_vec()));
        }
        found
    }
}

/// What a guest finds after a start with this disk. It can always save after that.
fn found(disk: &Disk) -> Vec<Named> {
    let mut disk = disk.clone();
    disk.left = usize::MAX;
    let (mut guest, saved) = Guest::load(&mut disk, false);
    let found = guest.all();
    let mut saved = saved.expect("the disk is not taken for the firmware's own");
    guest.set("After", 7, b"the cut");
    guest.save(&mut saved, &mut disk).unwrap();
    let (mut again, _) = Guest::load(&mut disk, false);
    assert_eq!(again.all(), guest.all());
    found
}

#[test]
fn lasting_variables_are_there_again() {
    let mut disk = Disk::new(0);
    disk.stable[SIZE as usize..].fill(9);
    let (mut guest, saved) = Guest::load(&mut disk, true);
    let mut saved = saved.unwrap();
    assert_eq!((guest.all(), disk.writes), (vec![], 0));
    guest.set("Lasts", 7, b"one");
    guest.set("Gone", 6, b"two");
    guest.set("Early", 3, b"three");
    guest.save(&mut saved, &mut disk).unwrap();
    // The mark, and the first copy.
    assert_eq!((disk.writes, disk.flushes), (2, 2));
    let lasts = ("Lasts".into(), b"one".to_vec());
    let early = ("Early".into(), b"three".to_vec());
    let (mut again, _) = Guest::load(&mut disk, true);
    assert_eq!(again.all(), [lasts.clone(), early]);
    // With Secure Boot, one that only programs before the system can see is not taken over.
    let (mut again, saved) = Guest::load(&mut disk, false);
    assert_eq!(again.all(), [lasts]);
    let mut saved = saved.unwrap();
    for i in 0..5_u8 {
        again.set("Lasts", 7, &[i + 1; 3]);
        again.save(&mut saved, &mut disk).unwrap();
        assert_eq!(
            (disk.writes, disk.flushes),
            (3 + usize::from(i), 3 + usize::from(i))
        );
        let (mut later, _) = Guest::load(&mut disk, false);
        assert_eq!(later.all(), again.all());
    }
    assert!(disk.stable[SIZE as usize..].iter().all(|&byte| byte == 9));
}

#[test]
fn a_store_that_is_full_is_saved_whole() {
    let mut disk = Disk::new(0);
    let (mut guest, saved) = Guest::load(&mut disk, false);
    let mut saved = saved.unwrap();
    let space = guest.store.space();
    let data = vec![7; usize::try_from(space.capacity / 2 - 64).unwrap()];
    guest.set("A", 7, &data);
    guest.set("B", 7, &data);
    assert!(guest.store.space().used + 128 >= space.capacity);
    guest.save(&mut saved, &mut disk).unwrap();
    // The next copy is a short one, and what the buffer had of the long one is not written.
    guest.set("A", 7, b"");
    guest.set("B", 7, b"short");
    guest.save(&mut saved, &mut disk).unwrap();
    let (mut again, _) = Guest::load(&mut disk, false);
    assert_eq!(again.all(), guest.all());
    let second = &disk.stable[PLACES[1] as usize..][..BLOCK];
    assert!(second[128..].iter().all(|&byte| byte == 0));
}

#[test]
fn a_cut_leaves_the_old_variables_or_the_new() {
    // Copies of one block, and of many.
    for size in [5, 20_000] {
        let mut disk = Disk::new(0);
        let (mut guest, saved) = Guest::load(&mut disk, false);
        let mut saved = saved.unwrap();
        let mut old = guest.all();
        for round in 0..4_u8 {
            guest.set("BootNext", 7, &vec![round + 1; size]);
            guest.set(&format!("Boot{round}"), 7, &[round; 9]);
            let new = guest.all();
            let mut steps = 0;
            // The power goes after so many writes and flushes.
            loop {
                let mut at_cut = disk.clone();
                at_cut.left = steps;
                let mut after = saved;
                let done = guest.save(&mut after, &mut at_cut);
                let sectors: usize = at_cut.pending.iter().map(|(_, b)| b.len() / SECTOR).sum();
                for many in 0..=sectors {
                    let some = [
                        found(&at_cut.cut(|i| i < many)),
                        found(&at_cut.cut(|i| i >= many)),
                        found(&at_cut.cut(|i| (i * 7 + many) % 3 != 0)),
                    ];
                    for some in some {
                        assert!(some == old || some == new, "{some:?}");
                    }
                }
                if done.is_ok() {
                    assert_eq!(found(&at_cut), new);
                    disk = at_cut;
                    disk.left = usize::MAX;
                    // The next save comes after a restart, or in the same start.
                    saved = after;
                    if round % 2 == 0 {
                        let loaded = Guest::load(&mut disk, false);
                        (guest, saved) = (loaded.0, loaded.1.unwrap());
                    }
                    break;
                }
                steps += 1;
            }
            assert_eq!(steps, if round == 0 { 4 } else { 2 });
            old = new;
        }
    }
}

#[test]
fn a_save_that_failed_is_done_again_in_the_same_place() {
    let mut disk = Disk::new(0);
    let (mut guest, saved) = Guest::load(&mut disk, false);
    let mut saved = saved.unwrap();
    guest.set("V", 7, b"old");
    guest.save(&mut saved, &mut disk).unwrap();
    let old = guest.all();
    guest.set("V", 7, b"new");
    for _ in 0..3 {
        disk.left = 0;
        assert_eq!(guest.save(&mut saved, &mut disk), Err(Broken));
        // Whatever of it is on the disk, the last good copy is untouched.
        let mut torn = disk.cut(|i| i == 1);
        let (mut again, _) = Guest::load(&mut torn, false);
        assert!([old.clone(), guest.all()].contains(&again.all()));
    }
    disk.left = usize::MAX;
    guest.save(&mut saved, &mut disk).unwrap();
    assert_eq!(found(&disk), guest.all());
}

#[test]
fn what_belongs_to_somebody_else_is_left_alone() {
    let refused = |disk: &mut Disk| {
        let before = disk.stable.clone();
        let (mut guest, saved) = Guest::load(disk, true);
        assert_eq!((guest.all(), disk.writes), (vec![], 0));
        assert_eq!(before, disk.stable);
        saved.err()
    };
    assert_eq!(refused(&mut Disk::new(1)), Some(Unused::Foreign));
    // One byte somewhere is enough.
    for at in [0, 23, 511, 512, 4096, 0x1_0000, 0x9_0001, SIZE as usize - 1] {
        let mut disk = Disk::new(0);
        disk.stable[at] = 1;
        assert_eq!(refused(&mut disk), Some(Unused::Foreign), "{at}");
    }
    // The mark in another place, and one of another version.
    for (at, version) in [(PART, 1), (0, 2)] {
        let mut disk = Disk::new(0);
        disk.stable[at..at + 24].copy_from_slice(&lean_boot_saved::MARK);
        disk.stable[at + 16] = version;
        assert_eq!(refused(&mut disk), Some(Unused::Foreign));
    }
    // What is past the part that is used does not matter.
    let mut disk = Disk::new(0);
    disk.stable[SIZE as usize] = 1;
    assert_eq!(refused(&mut disk), None);
    // A disk that fails at any read.
    let mut disk = Disk::new(0);
    let (mut guest, saved) = Guest::load(&mut disk, true);
    guest.set("V", 7, b"x");
    guest.save(&mut saved.unwrap(), &mut disk).unwrap();
    for left in 0..4 {
        disk.writes = 0;
        disk.left = left;
        assert_eq!(refused(&mut disk), Some(Unused::Broken), "{left}");
    }
}

#[test]
fn damaged_copies_mean_no_variables() {
    let mut disk = Disk::new(0);
    disk.stable[..24].copy_from_slice(&lean_boot_saved::MARK);
    assert_eq!(found(&disk), []);
    for place in PLACES {
        disk.stable[place as usize..][..COPY].fill(0xff);
    }
    assert_eq!(found(&disk), []);
}

#[test]
fn only_lasting_variables_make_a_difference() {
    let mut disk = Disk::new(0);
    let (mut one, saved) = Guest::load(&mut disk, false);
    let saved = saved.unwrap();
    let mut other = Guest::new();
    let same = |one: &mut Guest, other: &mut Guest| saved.same(&mut one.store, &mut other.store);
    assert!(same(&mut one, &mut other));
    one.set("Volatile", 6, b"x");
    one.set("Early", 3, b"x");
    assert!(same(&mut one, &mut other) && same(&mut other, &mut one));
    one.set("Lasts", 7, b"x");
    assert!(!same(&mut one, &mut other) && !same(&mut other, &mut one));
    other.set("Lasts", 7, b"y");
    assert!(!same(&mut one, &mut other));
    other.set("Lasts", 7, b"x");
    assert!(same(&mut one, &mut other));
}

#[test]
fn a_disk_that_somebody_else_has_written_to_is_seen() {
    let mut disk = Disk::new(0);
    let (mut guest, saved) = Guest::load(&mut disk, false);
    let mut saved = saved.unwrap();
    let mut buffer = Box::new([0x5a5a_5a5a_5a5a_5a5a; WORDS]);
    for round in 0..4_u8 {
        assert_eq!(saved.is_as_before(&mut disk, &mut buffer), Ok(true));
        // The mark, and the checksum and the number of each copy.
        for at in [0, 16, PLACES[0], PLACES[0] + 8, PLACES[1], PLACES[1] + 15] {
            let mut other = disk.clone();
            other.stable[at as usize] ^= 1;
            let before = other.stable.clone();
            assert_eq!(saved.is_as_before(&mut other, &mut buffer), Ok(false));
            assert_eq!((other.stable, other.writes), (before, disk.writes));
        }
        // Somebody else has done one more save, or has gone back to the disk of an earlier time.
        let earlier = disk.clone();
        let mut other = disk.clone();
        let (mut theirs, loaded) = Guest::load(&mut other, false);
        theirs.set("Theirs", 7, &[round]);
        theirs.save(&mut loaded.unwrap(), &mut other).unwrap();
        assert_eq!(saved.is_as_before(&mut other, &mut buffer), Ok(false));
        guest.set("V", 7, &[round; 3]);
        guest.save(&mut saved, &mut disk).unwrap();
        let mut earlier = earlier;
        assert_eq!(saved.is_as_before(&mut earlier, &mut buffer), Ok(false));
        // What is read at the next start is the same as what was written.
        if round % 2 == 1 {
            saved = Guest::load(&mut disk, false).1.unwrap();
        }
    }
    disk.left = 1;
    assert_eq!(saved.is_as_before(&mut disk, &mut buffer), Err(Broken));
}

#[test]
fn a_change_that_cannot_be_saved_is_taken_back() {
    let name = b"V\0";
    let mut store = Box::new(Store::new());
    store.start();
    let mut room = Box::new(Room {
        copy: [0; WORDS],
        before: [7; WORDS],
    });
    let mut disk = Disk::new(0);
    let mut saved = Saved::load(&mut disk, &mut room.copy, &mut store, true).unwrap();
    let mut set = |attributes: u64, data: &[u8], left: usize| {
        disk.left = left;
        let before = disk.writes;
        let work = |store: &mut Store<WORDS>| {
            let done = store.set(Vendor(1, 2), name, attributes, data, false);
            done.map_err(|_| Status::INVALID_PARAMETER)
        };
        let done = change(
            &mut store,
            &mut room,
            &mut saved,
            work,
            |saved, store, copy| saved.save(&mut disk, store, copy),
        );
        let found = store
            .find(Vendor(1, 2), name)
            .map(|v| v.data().as_slice().to_vec());
        (done, found, disk.writes - before)
    };
    let all = usize::MAX;
    let old = || Some(b"old".to_vec());
    assert_eq!(set(7, b"old", all), (Ok(()), old(), 2));
    assert_eq!(set(7, b"new", 1), (Err(Status::DEVICE_ERROR), old(), 1));
    // What changes nothing, or is refused, does not come to the disk.
    assert_eq!(set(7, b"old", 0), (Ok(()), old(), 0));
    let refused = Err(Status::INVALID_PARAMETER);
    assert_eq!(set(6, b"new", 0), (refused, old(), 0));
    assert_eq!(set(7, b"new", all), (Ok(()), Some(b"new".to_vec()), 1));
}
