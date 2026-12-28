// SPDX-License-Identifier: MIT
//! The bare-metal form: entry, console, exit and instruction counting.
//!
//! It runs at EL1 with the MMU off, on a machine with semihosting. Its counts are exact
//! when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::hint::black_box;
use core::panic::PanicInfo;

use lean_boot_fat::{Next as Step, Place as Cluster};
use lean_boot_handles::{ENTRIES as ROWS, Protocol, words as rows};
use lean_boot_loader::Next;
use lean_boot_mapping::{Firmware, Need, PAGE, Use};
use lean_boot_memory::{ENTRIES, Kind, Place, words};
use lean_boot_names::{Names, Wanted};
use lean_boot_order::Attempt;
use lean_boot_partition::words as partition_words;
use lean_boot_queue::{Buffer, REQUESTS, Received, words as queue_words};
use lean_boot_variables::Vendor;

use crate::blocks;
use crate::boot::{self, Answers};
use crate::checks;
use crate::handles::{self, Calls as _, Handles};
use crate::hashes;
use crate::mapping::{self, Calls as _};
use crate::memory::{Calls, Linked, Maps, Prepare, Space};
use crate::names;
use crate::packages;
use crate::partitions::{self, Question, Tables};
use crate::programs::{self, Opens, Reads as _};
use crate::queue::{self, Calls as _, Queues};
use crate::replay::{self, BLANK, Failure};
use crate::saved;
use crate::signatures;
use crate::variables::{self, Calls as _, Stores, Value};
use crate::volumes::{self, Asked};
use crate::written_memory::Written;
use crate::{
    BOOT, DEVICES, DISKS, DIVIDERS, FRAMES, HASHES, LISTS, LOADERS, MAPPERS, MAPS, NAMES, PACKAGES,
    PARTITIONS, QUEUES, READERS, ROOM, SIGNATURES, STORES, TABLES, VOLUMES, devices, written,
    written_boot, written_devices, written_handles, written_mapping, written_names,
    written_packages, written_partitions, written_programs, written_queue, written_saved,
    written_variables, written_volumes,
};

global_asm!(
    ".section .text.entry, \"ax\"",
    ".global entry",
    "entry:",
    "adrp x9, stack_top",
    "add x9, x9, :lo12:stack_top",
    "mov sp, x9",
    "bl {run}",
    run = sym run,
);

/// Replays, measures and stops the machine with the result.
extern "C" fn run() -> ! {
    let mut good = true;
    for (name, read) in READERS {
        good &= says("device tree", name, replay::replay(read));
    }
    {
        let mut space = Space::new();
        for (name, live) in MAPS {
            good &= says("memory map", name, live(&mut space));
        }
        good &= measure().is_some() && measure_map(&mut space).is_some();
    }
    good &= small_blocks();
    let mut space = handles::Space::new();
    for (name, keep) in TABLES {
        good &= says("handles", name, keep(&mut space));
    }
    good &= map_pages();
    for (name, open) in LOADERS {
        good &= says("programs", name, open());
    }
    for (name, serve) in QUEUES {
        good &= says("virtio queue", name, serve());
    }
    for (name, answer) in DEVICES {
        good &= says("devices", name, devices::replay(answer));
    }
    good &= measure_handles(&mut space).is_some() && measure_loader().is_some();
    good &= measure_queue().is_some() && measure_devices().is_some();
    for (what, readers) in [
        ("partition tables", PARTITIONS),
        ("FAT volumes", VOLUMES),
        ("directories", NAMES),
        ("boot order, options and dates", BOOT),
        ("lists of packages", PACKAGES),
    ] {
        for (name, read) in readers {
            good &= says(what, name, read());
        }
    }
    good &= measure_partitions().is_some() && measure_volume().is_some();
    good &= measure_directory().is_some() && measure_boot().is_some();
    good &= measure_packages().is_some() && keep_variables();
    good &= save_variables();
    for (name, hash) in HASHES {
        good &= says("SHA-256", name, hashes::replay(hash));
    }
    good &= measure_hashes().is_some();
    for (name, divide) in DIVIDERS {
        good &= says("hashed bytes", name, checks::replay_files(divide));
    }
    for (name, allows) in LISTS {
        good &= says("hash lists", name, checks::replay_lists(allows));
    }
    for (name, fits) in FRAMES {
        good &= says("signed lists", name, checks::replay_signed(fits));
    }
    good &= measure_checks().is_some();
    for (name, signed) in SIGNATURES {
        good &= says("signatures", name, signatures::replay(signed));
    }
    good &= measure_signatures().is_some();
    stop(u64::from(!good))
}

/// Replays and measures the small blocks. Their room is given back at the end.
#[inline(never)]
fn small_blocks() -> bool {
    let mut space = blocks::Space::new();
    says(
        "small blocks",
        "compiled from Lean",
        blocks::replay(&mut space),
    ) && measure_blocks(&mut space).is_some()
}

/// Replays and measures the stores of variables. Their room is given back at the end.
#[inline(never)]
fn keep_variables() -> bool {
    let mut space = [0x5a5a_5a5a_5a5a_5a5a; _];
    let mut good = true;
    for (name, keep) in STORES {
        good &= says("variables", name, keep(&mut space));
    }
    good && measure_variables(&mut space).is_some()
}

/// Replays and measures variables on a disk. Their room is given back at the end.
#[inline(never)]
fn save_variables() -> bool {
    let mut space = saved::Space::new();
    let mut good = true;
    for (name, last) in DISKS {
        good &= says("variables on a disk", name, last(&mut space));
    }
    good && measure_saves(&mut space).is_some()
}

/// Counts the instructions to save a store and to load it, for a few variables and for many.
fn measure_saves(space: &mut saved::Space) -> Option<()> {
    for (variables, bytes) in [(10, 100), (100, 600)] {
        let mut counts = [[0; 2]; 2];
        let [linked, direct] = &mut counts;
        saved::prepare(space, variables, bytes)?;
        saved::round::<saved::Linked>(space, |i, act| time(linked, i, act))?;
        saved::prepare(space, variables, bytes)?;
        saved::round::<written_saved::Written>(space, |i, act| time(direct, i, act))?;
        writeln!(
            Console,
            "{variables} variables of {bytes} bytes on a disk, instructions:"
        )
        .ok()?;
        compare(&["to make a copy", "to read one"], linked, direct)?;
    }
    Some(())
}

/// Counts the instructions of one of several things.
fn time(counts: &mut [u64], which: usize, act: &mut dyn FnMut()) {
    if let Some(to) = counts.get_mut(which) {
        count(to, act);
    }
}

/// Replays and measures the page tables. Their room is given back at the end.
#[inline(never)]
fn map_pages() -> bool {
    let mut space = mapping::Space::new();
    let mut good = true;
    for (name, map) in MAPPERS {
        good &= says("page tables", name, map(&mut space));
    }
    good && measure_mapping(&mut space).is_some()
}

/// Says how a replay went, and whether it went well.
fn says(what: &str, name: &str, answers: Result<usize, Failure>) -> bool {
    match answers {
        Ok(calls) => writeln!(
            Console,
            "{what}, {name}: {calls} answers agree with the specification"
        ),
        Err(e) => writeln!(Console, "{what}, {name}: {e}").and(Err(fmt::Error)),
    }
    .is_ok()
}

/// Prints the counts of some calls beside those of the same calls written in Rust.
fn compare(names: &[&str], linked: &[u64], direct: &[u64]) -> Option<()> {
    for ((name, lean), rust) in names.iter().zip(linked).zip(direct) {
        // A count of 0 means that nothing was counted.
        if *lean == 0 || *rust == 0 {
            return None;
        }
        writeln!(
            Console,
            "  {name}: {lean} instructions compiled from Lean, {rust} written in Rust"
        )
        .ok()?;
    }
    Some(())
}

/// Counts the instructions of calls on a small table of handles and on one that is nearly full.
fn measure_handles(space: &mut handles::Space) -> Option<()> {
    for more in [4, 500] {
        let linked = handle_calls::<handles::Linked>(space, more)?;
        let direct = handle_calls::<written_handles::Written>(space, more)?;
        writeln!(Console, "table of {more} protocols, instructions:").ok()?;
        let names = [
            "to make a handle",
            "to add a protocol to it",
            "to find that protocol",
            "to take it away",
            "to refuse a closed handle",
        ];
        compare(&names, &linked, &direct)?;
    }
    Some(())
}

/// The instructions of one call of each sort, on the newest handle of so many.
fn handle_calls<H: Handles>(space: &mut handles::Space, handles: u64) -> Option<[u64; 5]> {
    let (id, other) = black_box((Protocol(1, 2), Protocol(1, 3)));
    let mut table = H::start::<{ rows(ROWS) }, ROWS>(space)?;
    for i in 0..handles {
        table.create(id, i).ok()?;
    }
    let mut counts = [0; 5];
    let [create, install, find, uninstall, refuse] = &mut counts;
    let handle = count(create, || table.create(id, 7)).ok()?;
    count(install, || table.install(black_box(handle), other, 8)).ok()?;
    let found = count(find, || table.find(black_box(handle), other)).ok()?;
    count(uninstall, || table.uninstall(handle, other, black_box(8))).ok()?;
    let refused = count(refuse, || {
        table.find(black_box(handles.wrapping_add(9)), id)
    });
    (found == 8 && refused.is_err()).then_some(counts)
}

/// Counts the instructions of calls on page tables for 1 GiB of RAM.
fn measure_mapping(space: &mut mapping::Space) -> Option<()> {
    let linked = mapping_calls::<mapping::Linked>(space)?;
    let direct = mapping_calls::<written_mapping::Written>(space)?;
    writeln!(Console, "page tables for 1 GiB of RAM, instructions:").ok()?;
    let names = [
        "to start",
        "to map the RAM",
        "to place the firmware",
        "to map the first device",
        "to divide memory for 256 pages, which takes two tables",
        "to make 256 pages code",
        "to make one page data",
        "to look at one byte",
        "to look at 1 MiB",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of one call of each sort, in the order in which the firmware makes them.
fn mapping_calls<M: mapping::Maps>(space: &mut mapping::Space) -> Option<[u64; 9]> {
    const RAM: u64 = 0x4000_0000;
    const PROGRAM: u64 = RAM + 0x1010_1000;
    let at = RAM + 0x20_0000;
    let firmware = black_box(Firmware {
        code: at,
        constants: at + 0x2_0000,
        data: at + 0x3_0000,
        guard: at + 0x8_0000,
        stack: at + 0x8_1000,
        end: at + 0xa_0000,
    });
    let mut counts = [0; 9];
    let [start, ram, place, device, divide, code, data, byte, range] = &mut counts;
    let mut tables = count(start, || M::start(space, firmware.data, &firmware));
    count(ram, || tables.ram(black_box(RAM), 1 << 30)).ok()?;
    count(place, || {
        tables.place(black_box(RAM + 0x800_0000), 0x10_0000)
    })
    .ok()?;
    count(device, || {
        tables.device(black_box(0x900_0000), PAGE, 0x34, 4)
    })
    .ok()?;
    let before = tables.used();
    count(divide, || tables.divide(black_box(PROGRAM), 256)).ok()?;
    let new = tables.used().checked_sub(before)?;
    count(code, || tables.permit(black_box(PROGRAM), 256, Use::Code)).ok()?;
    count(data, || tables.permit(black_box(PROGRAM), 1, Use::Data)).ok()?;
    let one = count(byte, || tables.usable(black_box(PROGRAM), 1, Need::Data));
    let all = count(range, || {
        tables.usable(black_box(PROGRAM), 1 << 20, Need::Read)
    });
    (one && all && new == 2).then_some(counts)
}

/// Counts the instructions of reading one program and of finding its words to relocate.
fn measure_loader() -> Option<()> {
    let mut memory = [0; programs::BYTES];
    let size = programs::first(&mut memory).ok()?;
    let file = memory.get(..size)?;
    let (words, linked) = program_calls::<programs::Linked>(file)?;
    let (same, direct) = program_calls::<written_programs::Written>(file)?;
    if words != same {
        return None;
    }
    writeln!(
        Console,
        "program of 5 parts and {words} words to relocate, instructions:"
    )
    .ok()?;
    let names = ["to read its headers", "to find every word"];
    compare(&names, &linked, &direct)
}

/// How many words there are to relocate, and the instructions to open a file and to find them.
fn program_calls<O: Opens>(file: &[u8]) -> Option<(u64, [u64; 2])> {
    let mut words = [0; lean_boot_loader::words(6)];
    let mut counts = [0; 2];
    let [open, find] = &mut counts;
    let mut program = count(open, || O::open(black_box(file), &mut words)).ok()?;
    let mut found = 0_u64;
    let last = count(find, || {
        loop {
            match program.next_word() {
                Next::Word(offset) => {
                    black_box(offset);
                    found = found.wrapping_add(1);
                }
                last => return last,
            }
        }
    });
    (last == Next::Finished).then_some((found, counts))
}

/// Counts the instructions of calls on a queue.
fn measure_queue() -> Option<()> {
    let linked = queue_calls::<queue::Linked>()?;
    let direct = queue_calls::<written_queue::Written>()?;
    writeln!(Console, "virtio queue of 64 descriptors, instructions:").ok()?;
    let names = [
        "to start it",
        "to make the first request, of three buffers",
        "to make the last, with 20 pending",
        "to see that nothing is new",
        "to take a completion",
        "to refuse a false one",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of one call of each sort.
fn queue_calls<Q: Queues>() -> Option<[u64; 6]> {
    let memory = black_box(Buffer {
        start: 1 << 30,
        length: 1 << 20,
    });
    let part = |at: u64, length| Buffer {
        start: at.wrapping_add(1 << 30),
        length,
    };
    let buffers = black_box([part(0, 16), part(4096, 1 << 16), part(16, 1)]);
    let mut counts = [0; 6];
    let [start, first, last, nothing, done, refused] = &mut counts;
    let mut queue = count(start, || {
        <Q::Queue<{ queue_words(REQUESTS) }, REQUESTS> as queue::Calls>::new(64, memory)
    })?;
    count(first, || queue.submit(&buffers, 65_537)).ok()?;
    for _ in 0..19 {
        queue.submit(&buffers, 65_537).ok()?;
    }
    count(last, || queue.submit(&buffers, 65_537)).ok()?;
    let none = count(nothing, || queue.receive(black_box(0), 0, 0));
    let one = count(done, || queue.receive(black_box(1), 60, 65_537));
    let wrong = count(refused, || queue.receive(black_box(2), 60, 1));
    let good = matches!(one, Received::Done { ticket: 21, .. });
    (none == Received::Nothing && good && wrong == Received::Broken).then_some(counts)
}

/// Counts the instructions of some decisions on what a disk and a terminal say.
fn measure_devices() -> Option<()> {
    let linked = device_calls(devices::linked)?;
    let direct = device_calls(written_devices::written)?;
    writeln!(Console, "what devices say, instructions:").ok()?;
    let names = [
        "to check a transfer",
        "to find its sector",
        "to judge a completion",
        "to read a key of 6 bytes",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of each. Those to pick the call by its number are among them.
fn device_calls(answer: devices::Answer) -> Option<[u64; 4]> {
    let mut counts = [0; 4];
    let [check, sector, whole, key] = &mut counts;
    let checked = count(check, || answer(6, black_box([1 << 20, 512, 7, 1 << 16])));
    count(sector, || answer(7, black_box([512, 7, 1 << 16, 0])));
    count(whole, || answer(9, black_box([513, 513, 0, 0])));
    let read = count(key, || {
        black_box(b"\x1b[1;5C").iter().try_fold(0, |word, &byte| {
            answer(13, [word & 0xffff, byte.into(), 0, 0])
        })
    });
    (checked == Some(0) && read == Some(3 << 32)).then_some(counts)
}

/// Counts the instructions of reading a partition table, and of its checksum.
#[inline(never)]
fn measure_partitions() -> Option<()> {
    let linked = partition_calls::<partitions::Linked>()?;
    let direct = partition_calls::<written_partitions::Written>()?;
    writeln!(Console, "partition table of 8 entries, instructions:").ok()?;
    let names = [
        "to sum its 1,024 bytes of entries",
        "to read the header and the entries",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of each.
fn partition_calls<T: Tables>() -> Option<[u64; 2]> {
    let (header, entries) = partitions::first().ok()?;
    let (header, entries) = black_box((header.get(), entries.get()));
    let mut counts = [0; 2];
    let [sum, read] = &mut counts;
    let second = count(sum, || T::sum(&[entries]));
    let start = header.first_chunk::<16>()?;
    let first = T::sum(&[start, &[0; 4], header.get(20..T::header_size(header)?)?]);
    let question = Question {
        blocks: 1 << 40,
        lba: 1,
        sums: [first, second],
    };
    let table = count(read, || {
        T::gpt::<{ partition_words(8) }>(header, entries, black_box(question))
    });
    table.ok()?.2.ok()?;
    Some(counts)
}

/// Counts the instructions of hashing.
#[inline(never)]
fn measure_hashes() -> Option<()> {
    let [linked, direct] = HASHES.map(|(_, hash)| hash_calls(hash));
    writeln!(Console, "SHA-256, instructions:").ok()?;
    let names = ["to hash 32 bytes", "to hash 1 MiB, in pieces of 4 KiB"];
    compare(&names, &linked?, &direct?)
}

/// The instructions of each.
fn hash_calls(hash: hashes::Hash) -> Option<[u64; 2]> {
    let page = [0; 4096];
    let page: &[u8] = black_box(&page);
    let short = page.get(..32)?;
    let mut counts = [0; 2];
    let [one, many] = &mut counts;
    black_box(count(one, || hash(&[short])));
    let whole = count(many, || hash(&[page; 256]));
    // The hash of 1 MiB of zeros, as Python's `hashlib` has it.
    whole
        .starts_with(&[0x30, 0xe1, 0x49, 0x55])
        .then_some(counts)
}

/// Counts the instructions of the checks before a program is loaded.
#[inline(never)]
fn measure_checks() -> Option<()> {
    let mut list = [0; checks::LONG];
    checks::fill(&mut list);
    let hash: &[u8; 32] = list.last_chunk()?;
    let file = checks::signed();
    let mut counts = [[0; 3]; 2];
    let calls = DIVIDERS.iter().zip(LISTS);
    for ([places, last, none], ((_, divide), (_, allows))) in counts.iter_mut().zip(calls) {
        let found = count(places, || divide(black_box(&file)))?;
        let good = found.stop < file.len()
            && count(last, || allows(black_box(&list), hash))
            && !count(none, || allows(black_box(&list), &[0; 32]));
        good.then_some(())?;
    }
    let [linked, direct] = counts;
    writeln!(Console, "checks before loading, instructions:").ok()?;
    let names = [
        "to find what is hashed of a signed program",
        "to find the last of 100 hashes",
        "to look for a hash that is not among 100",
    ];
    compare(&names, &linked, &direct)
}

/// Counts the instructions of checking a signature.
#[inline(never)]
fn measure_signatures() -> Option<()> {
    let (key, bytes) = signatures::right()?;
    let file = checks::framed();
    let mut counts = [[0; 2]; 2];
    let calls = SIGNATURES.iter().zip(FRAMES);
    for ([one, frame], ((_, signed), (_, fits))) in counts.iter_mut().zip(calls) {
        count(one, || signed(black_box(key), black_box(bytes)))?;
        count(frame, || fits(black_box(&file), 0)).then_some(())?;
    }
    let [linked, direct] = counts;
    writeln!(Console, "signatures, instructions:").ok()?;
    let names = [
        "to check one of a short message",
        "to look at what surrounds a signed list",
    ];
    compare(&names, &linked, &direct)
}

/// Counts the instructions of reading a volume, and of finding a file in its table.
#[inline(never)]
fn measure_volume() -> Option<()> {
    let (steps, linked) = volume_calls::<lean_boot_fat::Volume>()?;
    let (same, direct) = volume_calls::<written_volumes::Written>()?;
    if steps != same {
        return None;
    }
    writeln!(Console, "FAT16 volume, instructions:").ok()?;
    let names = ["to read its first sector", "to follow 1,000 clusters"];
    compare(&names, &linked, &direct)
}

/// How many runs there are, and the instructions of each call.
fn volume_calls<R: volumes::Reads>() -> Option<(u64, [u64; 2])> {
    const CLUSTERS: usize = 1000;
    let image = volumes::second().ok()?;
    // A chain of clusters that follow each other, with a gap after every eighth.
    let mut table = [0; 2 * (CLUSTERS * 2)];
    let (entries, _) = table.as_chunks_mut::<2>();
    let mut at: usize = 2;
    for i in 1..CLUSTERS {
        let next = at.checked_add(if i.is_multiple_of(8) { 2 } else { 1 })?;
        *entries.get_mut(at)? = u16::try_from(next).ok()?.to_le_bytes();
        at = next;
    }
    let mut counts = [0; 2];
    let [open, follow] = &mut counts;
    let sector = black_box(image.boot.get());
    let mut volume = count(open, || R::open(sector, volumes::BLOCKS[1]))?;
    let ([_, _, cluster, _], _) = volume.shape();
    let size = cluster.checked_mul(CLUSTERS as u64)?;
    let asked = Asked::File {
        first: 2,
        size,
        from: Cluster {
            cluster: 2,
            index: 0,
        },
        offset: 0,
        length: size,
    };
    let mut runs = 0_u64;
    let table = black_box(table.as_slice());
    count(follow, || {
        volume.read(asked, |step| match step {
            Step::Table { number, .. } => Some(volumes::part(table, number)),
            Step::Refused => None,
            _ => {
                runs = runs.wrapping_add(1);
                Some(None)
            }
        })
    })?;
    Some((runs, counts))
}

/// Counts the instructions of reading the entries of a directory.
#[inline(never)]
fn measure_directory() -> Option<()> {
    let (entries, linked) = directory_calls::<Names>()?;
    let (same, direct) = directory_calls::<written_names::Written>()?;
    if entries != same {
        return None;
    }
    writeln!(Console, "directory of {entries} files, instructions:").ok()?;
    let names = ["to read every entry", "to compare each with a name"];
    compare(&names, &linked, &direct)
}

/// How many entries there are, and the instructions of reading and comparing them.
fn directory_calls<R: names::Reads>() -> Option<(u64, [u64; 2])> {
    let block = names::first().ok()?;
    let bytes = black_box(block.get());
    let wanted: [u16; 11] = black_box(*b"BOOTAA64EFI").map(u16::from);
    let mut reader = R::new();
    let (mut entries, mut reading, mut comparing) = (0_u64, 0_u64, 0_u64);
    let mut slot = 0;
    loop {
        let mut one = 0;
        let found = count(&mut one, || {
            reader.next(bytes, true, Wanted::Files, black_box(slot))
        });
        reading = reading.wrapping_add(one);
        if !found {
            return Some((entries, [reading, comparing]));
        }
        count(&mut one, || reader.is(&wanted));
        comparing = comparing.wrapping_add(one);
        let [at, ..] = reader.numbers();
        slot = at.wrapping_add(1);
        entries = entries.wrapping_add(1);
    }
}

/// Counts the instructions of the choice of what to boot, of an option and of dates.
#[inline(never)]
fn measure_boot() -> Option<()> {
    let linked = boot_calls::<boot::Linked>()?;
    let direct = boot_calls::<written_boot::Written>()?;
    writeln!(Console, "what to boot, and the clock, instructions:").ok()?;
    let names = [
        "to choose the third thing to try",
        "to read an option of 60 bytes",
        "to give the last date",
        "to count its seconds",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of each.
fn boot_calls<A: Answers>() -> Option<[u64; 4]> {
    let next = black_box([1, 0]);
    let order = black_box([2, 0, 3, 0, 4, 0]);
    let option = black_box(
        b"\x01\0\0\0\x1c\0L\0i\0n\0u\0x\0\0\0\
          \x04\x04\x18\0\\\0l\0i\0n\0u\0x\0.\0e\0f\0i\0\x7f\xff\x04\0a=b c=d e=",
    );
    let mut counts = [0; 4];
    let [choose, read, date, seconds] = &mut counts;
    let third = count(choose, || A::attempt(&next, &order, 4, black_box(2)))?;
    let path = count(read, || A::read(option)).ok()?.path;
    let last = count(date, || A::date(black_box(u32::MAX)));
    let same = count(seconds, || A::seconds(black_box(&last)));
    let good = third == Attempt::Option(3) && path.len() == 28 && same == Some(u32::MAX);
    good.then_some(counts)
}

/// The bytes of a package of 100 strings of 8 characters, after a header of 20 bytes.
const STRINGS: usize = 50 + 100 * 19;

/// Counts the instructions of questions about a list with 100 strings.
#[inline(never)]
fn measure_packages() -> Option<()> {
    let linked = package_calls::<packages::Linked>()?;
    let direct = package_calls::<written_packages::Written>()?;
    writeln!(Console, "a list with 100 strings, instructions:").ok()?;
    let names = [
        "to check all of it",
        "to find its package of strings",
        "to find the first string",
        "to find the last one",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of each.
#[inline(never)]
fn package_calls<A: packages::Answers>() -> Option<[u64; 4]> {
    use packages::Question as Q;
    let mut list = [0; 20 + STRINGS + 4];
    let (head, rest) = list.split_at_mut(20);
    let size = u32::try_from(20 + STRINGS + 4).ok()?;
    head.get_mut(16..)?.copy_from_slice(&size.to_le_bytes());
    let (package, end) = rest.split_at_mut(STRINGS);
    end.copy_from_slice(&[4, 0, 0, 0xdf]);
    let size = u32::try_from(STRINGS).ok()? | 4 << 24;
    package.get_mut(..4)?.copy_from_slice(&size.to_le_bytes());
    package.get_mut(8..9)?.copy_from_slice(&[49]);
    package.get_mut(46..48)?.copy_from_slice(b"en");
    for block in package.get_mut(49..)?.chunks_exact_mut(19) {
        block.copy_from_slice(b"\x14S\0t\0r\0i\0n\0g\0 \0x\0\0\0");
    }
    let list = black_box(&list);
    let package = list.get(20..)?.get(..STRINGS)?;
    let mut counts = [0; 4];
    let [check, find, first, last] = &mut counts;
    count(check, || A::answer(Q::Good, list))?;
    count(find, || A::answer(Q::Typed(4, None, 20), list))?;
    let one = count(first, || A::answer(Q::String(1), package))?;
    let all = count(last, || A::answer(Q::String(black_box(100)), package))?;
    (one.get(3) == Some(&68) && all.get(3) == Some(&1949)).then_some(counts)
}

/// Counts the instructions of calls on a store of 20 variables.
fn measure_variables(space: &mut variables::Space) -> Option<()> {
    let linked = variable_calls::<variables::Linked>(space)?;
    let direct = variable_calls::<written_variables::Written>(space)?;
    writeln!(Console, "store of 20 variables, instructions:").ok()?;
    let names = [
        "to write one more, of 64 bytes",
        "to find it",
        "to find what follows the first",
        "to write the first again",
        "to add 4 KiB to it",
        "to take it away",
    ];
    compare(&names, &linked, &direct)
}

/// The instructions of one call of each sort.
fn variable_calls<S: Stores>(space: &mut variables::Space) -> Option<[u64; 6]> {
    let vendor = black_box(Vendor(1, 2));
    let bytes = black_box([7; 4096]);
    let value = |length: usize, more| {
        Some(Value {
            attributes: 7,
            data: bytes.get(..length)?,
            more,
        })
    };
    let mut store = S::start(space);
    let mut name = *b"B\0o\0o\0t\0A\0A\0A\0A\0";
    for i in 0..20 {
        name[14] = i;
        store.set(vendor, &name, value(64, false)?).ok()?;
    }
    let first = black_box(*b"B\0o\0o\0t\0A\0A\0A\0\0\0");
    let last = black_box(*b"B\0o\0o\0t\0A\0A\0A\0\x14\0");
    let mut counts = [0; 6];
    let [write, find, next, again, more, remove] = &mut counts;
    let (one, large) = (value(64, false)?, value(4096, true)?);
    let nothing = value(0, false)?;
    count(write, || store.set(vendor, &last, one)).ok()?;
    let found = count(find, || store.find(vendor, &last).is_some());
    let follows = count(next, || matches!(store.next(vendor, &first), Some(Some(_))));
    count(again, || store.set(vendor, &first, one)).ok()?;
    count(more, || store.set(vendor, &first, large)).ok()?;
    count(remove, || store.set(vendor, &first, nothing)).ok()?;
    // Each of the 20 takes five words, two for its name and eight for its data.
    (found && follows && store.used() == 20 * 15 * 8).then_some(counts)
}

/// Counts the instructions of calls on a small map and on one that is nearly full.
fn measure_map(space: &mut Space) -> Option<()> {
    for more in [2, 1000] {
        let (entries, linked) = calls::<Linked>(space, more)?;
        let (same, direct) = calls::<Written>(space, more)?;
        if entries != same {
            return None;
        }
        writeln!(Console, "memory map of {entries} entries, instructions:").ok()?;
        let names = [
            "to allocate a page",
            "to free it",
            "to allocate a block",
            "to free it",
            "to refuse an old key",
            "to read the map",
        ];
        compare(&names, &linked, &direct)?;
    }
    Some(())
}

/// The entries of a map in which so many pages were given out one at a time, of two kinds in
/// turn, and the instructions of one call of each sort. The free memory is below all of them,
/// so a call has to look at every entry, and to move each if their number changes.
fn calls<M: Maps>(space: &mut Space, pages: u32) -> Option<(u64, [u64; 6])> {
    const RAM: u64 = 0x4000_0000;
    let start = M::start::<{ words(ENTRIES) }, ENTRIES>(space)?;
    let start = start.add(RAM, 1 << 30).ok()?;
    let start = start.take(RAM, 1 << 20, Kind::BOOT_CODE).ok()?;
    let mut map = start.done();
    let kinds = [Kind::LOADER_CODE, Kind::LOADER_DATA].into_iter().cycle();
    for (kind, _) in kinds.zip(0..pages) {
        map.allocate_pages(kind, Place::ANY, 1).ok()?;
    }
    let old = map.key().checked_sub(1)?;
    let entries = map.count();
    let mut counts = [0; 6];
    let [page, free_page, block, free_block, refuse, read] = &mut counts;
    let kind = black_box(Kind::BOOT_DATA);
    let at = count(page, || map.allocate_pages(kind, Place::ANY, 1)).ok()?;
    count(free_page, || map.free_pages(black_box(at), 1)).ok()?;
    let at = count(block, || map.allocate_pool(kind, black_box(100))).ok()?;
    count(free_block, || map.free_pool(black_box(at))).ok()?;
    let refused = count(refuse, || map.exit(black_box(old)));
    let sum = count(read, || {
        (0..map.count()).try_fold(0_u64, |sum, i| Some(sum ^ map.entry(i)?.pages))
    });
    black_box(sum?);
    (refused.is_err() && map.count() == entries).then_some((entries, counts))
}

/// Counts the instructions of a small block: the first of a region, and one after 1,000 others. The
/// allocators have no version in Rust to compare with.
fn measure_blocks(space: &mut blocks::Space) -> Option<()> {
    let mut memory = space.guest(1 << 30)?;
    let (kind, bytes) = black_box((Kind::LOADER_DATA, 100));
    let mut counts = [0; 3];
    let [first, later, free] = &mut counts;
    count(first, || memory.allocate_pool(kind, bytes)).ok()?;
    for _ in 0..1000 {
        memory.allocate_pool(kind, bytes).ok()?;
    }
    let at = count(later, || memory.allocate_pool(kind, bytes)).ok()?;
    count(free, || memory.free_pool(black_box(at))).ok()?;
    if memory.regions() != 1 || counts.contains(&0) {
        return None;
    }
    let [first, later, free] = counts;
    writeln!(
        Console,
        "small blocks: {first} instructions for the first, which takes a region, {later} after \
         1,000 others and {free} to free it"
    )
    .ok()
}

/// Does something and counts its instructions.
fn count<T>(instructions: &mut u64, work: impl FnOnce() -> T) -> T {
    let start = retired();
    let done = black_box(work());
    *instructions = between(start, retired());
    done
}

/// Counts the instructions of reading one tree, like that of QEMU's `virt` board.
fn measure() -> Option<()> {
    let mut memory = [0; 4096];
    let size = replay::first(&mut memory).ok()?;
    let tree = black_box(memory.get(..size)?);
    let mut words = [0; lean_boot_tree::words(ROOM)];
    let mut found = [BLANK; ROOM];

    let start = retired();
    let linked = lean_boot_tree::read(tree, &mut words).map(|f| f.count());
    let middle = retired();
    let direct = written::read(tree, &mut found);
    let end = retired();
    let (lean, rust) = (between(start, middle), between(middle, end));
    let nothing = between(end, retired());
    let first = black_box(*tree.first_chunk()?);
    let start = retired();
    let stated = black_box(lean_boot_tree::size(first));
    let sized = between(start, retired()).saturating_sub(nothing);

    // A count of 0 means that nothing was counted.
    if linked != direct || linked.ok()? == 0 || stated != Some(size) || lean == 0 || rust == 0 {
        return None;
    }
    let count = linked.ok()?;
    writeln!(
        Console,
        "device tree: {size} bytes and {count} findings take {lean} instructions compiled \
         from Lean, {rust} written in Rust; the size alone takes {sized}"
    )
    .ok()
}

/// The instructions from one reading of the counter to a later one. The counter has 32 bits and starts
/// again at 0 after them, so this is right for fewer than 2^32.
const fn between(start: u64, end: u64) -> u64 {
    end.wrapping_sub(start) & 0xffff_ffff
}

/// Instructions retired so far, from performance counter 0, which has 32 bits.
fn retired() -> u64 {
    /// The architectural event "instruction architecturally executed".
    const INST_RETIRED: u64 = 8;
    let count;
    // SAFETY: the program owns the performance monitor, and these registers affect no
    // memory. Setting them again to the same values keeps the count. Without `nomem`, no
    // load or store moves across.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) INST_RETIRED,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nostack, preserves_flags),
        );
    }
    count
}

/// The host's terminal, through semihosting.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        /// `SYS_WRITEC`: print the byte at the given address.
        const WRITE_BYTE: u64 = 3;
        for byte in text.as_bytes() {
            semihost(WRITE_BYTE, core::ptr::from_ref(byte).cast());
        }
        Ok(())
    }
}

/// Ends the run with an exit code.
fn stop(code: u64) -> ! {
    /// `SYS_EXIT`, whose argument is a reason and a code.
    const EXIT: u64 = 0x18;
    /// `ADP_Stopped_ApplicationExit`.
    const FINISHED: u64 = 0x2_0026;
    let argument = [FINISHED, code];
    loop {
        semihost(EXIT, argument.as_ptr());
    }
}

/// Makes a semihosting call that only reads its argument.
fn semihost(operation: u64, argument: *const u64) {
    // SAFETY: both callers pass a pointer to live data of the size their operation reads.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") operation => _,
            in("x1") argument,
            options(nostack, readonly),
        );
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    stop(1)
}
