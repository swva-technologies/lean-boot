// SPDX-License-Identifier: MIT
//! The drivers against a simulated device.

use std::vec::Vec;

use lean_boot_device::Kind;

use super::console::Console;
use super::disk::{Disk, SMALL, Transfer, Work};
use super::entropy::Entropy;
use super::simulated::{Simulated, Wrong};
use super::*;

/// Bytes that differ from their neighbors.
fn bytes(count: usize) -> Vec<u8> {
    (0..count)
        .map(|i| (i * 7 + i / 251 + i / 512) as u8)
        .collect()
}

/// Does some work, for at most so many looks.
fn finish(disk: &mut Disk<Simulated>, first: u64, mut work: Work<'_>) -> Progress {
    let mut transfer = Transfer::new(first);
    for _ in 0..100 {
        match disk.advance(&mut transfer, &mut work) {
            Progress::Waiting => disk.bus().work(),
            end => return end,
        }
    }
    Progress::Waiting
}

#[test]
fn a_disk_is_read_and_written() {
    let contents = bytes(3 << 20);
    for (block, most, largest) in [
        (512, 1024, u32::MAX),
        (4096, 1024, 5000),
        (512, 4, 700),
        (512, 7, 65535),
    ] {
        let mut device = Simulated::disk(contents.clone(), block);
        (device.most, device.configuration[2]) = (most, largest);
        let mut disk = Disk::start(device, true).ok().unwrap();
        assert_eq!(
            (disk.block_size(), disk.blocks()),
            (block, (3 << 20) / u64::from(block))
        );
        assert!(!disk.read_only() && disk.flushes());
        for (first, count) in [(0, 1), (5, 3), (17, 160), (disk.blocks() - 1, 1)] {
            let (start, length) = ((first as usize) * block as usize, count * block as usize);
            assert_eq!(disk.check(first, length as u64), Ok(()));
            let mut data = std::vec![0; length];
            // With small requests this takes more looks than `finish` has.
            for _ in 0..20 {
                if finish(&mut disk, first, Work::Read(&mut data)) == Progress::Done {
                    break;
                }
                disk.restart().unwrap();
            }
            if length <= 100 * largest as usize {
                assert_eq!(data, contents[start..start + length]);
                let new: Vec<u8> = data.iter().map(|byte| !byte).collect();
                assert_eq!(finish(&mut disk, first, Work::Write(&new)), Progress::Done);
                assert_eq!(disk.bus().data[start..start + length], new);
                assert_eq!(finish(&mut disk, first, Work::Write(&data)), Progress::Done);
            }
        }
        assert_eq!(finish(&mut disk, 0, Work::Flush), Progress::Done);
        assert_eq!(finish(&mut disk, 0, Work::Read(&mut [])), Progress::Done);
        assert_eq!(disk.bus().data, contents);
        disk.stop();
        assert!(!disk.bus().lives());
    }
}

#[test]
fn several_requests_are_on_their_way_at_once() {
    let mut device = Simulated::disk(bytes(1 << 20), 512);
    device.slow = true;
    let mut disk = Disk::start(device, true).ok().unwrap();
    let mut data = std::vec![0; 1 << 20];
    assert_eq!(finish(&mut disk, 0, Work::Read(&mut data)), Progress::Done);
    assert_eq!(data, bytes(1 << 20));
    // 16 requests of 64 KiB, four at a time.
    assert_eq!((disk.bus().requests, disk.bus().notified), (16, 4));
}

#[test]
fn a_small_area_does_one_request_at_a_time_and_needs_no_interrupt() {
    let mut device = Simulated::new(Kind::Disk, SMALL);
    device.data = bytes(1 << 20);
    device.configuration = [1 << 11, 0, u32::MAX, 0, 0, 512];
    device.offered = !(1 << 5);
    device.slow = true;
    let mut disk = Disk::start(device, false).ok().unwrap();
    let mut data = std::vec![0; 1 << 18];
    assert_eq!(finish(&mut disk, 8, Work::Read(&mut data)), Progress::Done);
    assert_eq!(data, bytes(1 << 20)[4096..][..1 << 18]);
    // Four requests of 64 KiB, each told of by itself.
    assert_eq!((disk.bus().requests, disk.bus().notified), (4, 4));
    assert_eq!(finish(&mut disk, 0, Work::Write(&data)), Progress::Done);
    assert_eq!(finish(&mut disk, 0, Work::Flush), Progress::Done);
    assert_eq!(disk.bus().data[..1 << 18], data);
    // The flags of the ring of requests, which only the driver writes.
    assert_eq!(disk.bus().load16(1024), 1);
    disk.restart().unwrap();
    assert_eq!(disk.bus().load16(1024), 1);

    let mut disk = Disk::start(Simulated::disk(bytes(1 << 16), 512), true)
        .ok()
        .unwrap();
    assert_eq!(disk.bus().load16(1024), 0);
    let less = Simulated::new(Kind::Disk, SMALL - 4096);
    assert!(Disk::start(less, false).is_err());
}

#[test]
fn a_disk_that_breaks_the_rules_is_reset() {
    for wrong in [Wrong::Stranger, Wrong::TooMuch, Wrong::Twice] {
        let mut disk = Disk::start(Simulated::disk(bytes(1 << 20), 512), true)
            .ok()
            .unwrap();
        disk.bus().wrong = wrong;
        let mut data = std::vec![0; 4096];
        let first = finish(&mut disk, 0, Work::Read(&mut data));
        let again = finish(&mut disk, 0, Work::Read(&mut data));
        assert!(
            first == Progress::Failed || again == Progress::Failed,
            "{wrong:?}"
        );
        assert!(!disk.bus().lives());
        // It stays so until it is started again.
        disk.bus().wrong = Wrong::Nothing;
        assert_eq!(
            finish(&mut disk, 0, Work::Read(&mut data)),
            Progress::Failed
        );
        disk.restart().unwrap();
        assert_eq!(finish(&mut disk, 0, Work::Read(&mut data)), Progress::Done);
        assert_eq!(data, bytes(4096));
    }
}

#[test]
fn an_error_ends_the_work_and_not_the_disk() {
    for wrong in [Wrong::Error, Wrong::TooLittle] {
        let mut disk = Disk::start(Simulated::disk(bytes(1 << 20), 512), true)
            .ok()
            .unwrap();
        disk.bus().wrong = wrong;
        let mut data = std::vec![0; 1 << 19];
        assert_eq!(
            finish(&mut disk, 0, Work::Read(&mut data)),
            Progress::Failed
        );
        // Nothing that came with an error is handed on.
        assert!(data.iter().all(|&byte| byte == 0));
        disk.bus().wrong = Wrong::Nothing;
        assert_eq!(finish(&mut disk, 0, Work::Read(&mut data)), Progress::Done);
        assert_eq!(data, bytes(1 << 19));
    }
}

#[test]
fn a_device_that_does_not_fit_is_left_alone() {
    let fails = |change: fn(&mut Simulated)| {
        let mut device = Simulated::disk(bytes(1 << 16), 512);
        change(&mut device);
        Disk::start(device, true).err()
    };
    assert_eq!(
        fails(|d| d.offered = u64::MAX ^ 1 << 32),
        Some(Problem::Features)
    );
    assert_eq!(fails(|d| d.most = 3), Some(Problem::Queue));
    assert_eq!(fails(|d| d.reset_takes = 9), Some(Problem::Stuck));
    assert_eq!(fails(|d| d.reset_takes = 4), None);
    assert_eq!(fails(|d| d.configuration[5] = 1024), Some(Problem::Shape));
    assert_eq!(fails(|d| d.configuration[0] = 0), Some(Problem::Shape));
    assert_eq!(
        fails(|d| d.configuration[1] = 1 << 23),
        Some(Problem::Shape)
    );
    assert_eq!(fails(|d| d.configuration[2] = 511), Some(Problem::Shape));
}

#[test]
fn a_disk_that_changes_its_size_is_not_used_again() {
    let mut disk = Disk::start(Simulated::disk(bytes(1 << 16), 512), true)
        .ok()
        .unwrap();
    disk.bus().configuration[0] += 1;
    assert_eq!(disk.restart(), Err(Problem::Shape));
    assert!(!disk.bus().lives());
}

#[test]
fn entropy_comes_in_parts() {
    let mut device = Simulated::new(Kind::Entropy, entropy::AREA);
    device.data = std::vec![1];
    let mut entropy = Entropy::start(device).ok().unwrap();
    let (mut out, mut done) = ([0; 1500], 0);
    while entropy.fill(&mut out, &mut done) == Progress::Waiting {}
    let mut byte = 1_u8;
    for got in out {
        byte = byte.wrapping_mul(5).wrapping_add(1);
        assert_eq!(got, byte);
    }
    // Nothing of it stays in the shared memory.
    assert!(entropy.bus().is_clear(3072, 1024));
    entropy.bus().wrong = Wrong::TooMuch;
    done = 0;
    while entropy.fill(&mut out, &mut done) == Progress::Waiting {}
    assert_eq!(done, 0);
    assert_eq!(entropy.fill(&mut out, &mut done), Progress::Failed);
    entropy.bus().wrong = Wrong::Nothing;
    entropy.restart().unwrap();
    while entropy.fill(&mut out, &mut done) == Progress::Waiting {}
    assert_eq!(done, out.len());
}

#[test]
fn output_is_batched_while_the_device_is_busy() {
    for most in [4, 1024] {
        let mut device = Simulated::new(Kind::Console, console::AREA);
        (device.slow, device.most) = (true, most);
        let mut console = Console::start(device).ok().unwrap();
        let before = console.bus().notified;
        for byte in b"hello, world" {
            assert_eq!(console.write(&[*byte]), 1);
        }
        assert!(!console.go_on());
        console.bus().work();
        assert!(!console.go_on());
        console.bus().work();
        assert!(console.go_on());
        assert_eq!(console.bus().data, b"hello, world");
        assert_eq!(console.bus().notified - before, 2);
        // More than there is room for.
        let (long, mut sent) = (bytes(10_000), 0);
        while sent < long.len() {
            sent += console.write(&long[sent..]);
            console.bus().work();
        }
        while !console.go_on() {
            console.bus().work();
        }
        assert_eq!(console.bus().data[12..], long);
    }
}

#[test]
fn input_goes_on_after_every_buffer_was_used() {
    for most in [4, 64] {
        let mut device = Simulated::new(Kind::Console, console::AREA);
        device.most = most;
        let mut console = Console::start(device).ok().unwrap();
        let (typed, mut got) = (bytes(5000), Vec::new());
        console.bus().typed = typed.clone();
        for _ in 0..200 {
            console.bus().work();
            console.collect(|byte| got.push(byte));
        }
        assert_eq!(got, typed);
        console.bus().wrong = Wrong::Stranger;
        console.bus().typed = bytes(9);
        console.bus().work();
        console.collect(|_| panic!("a byte of a request that is not there"));
        assert!(!console.works() && !console.bus().lives());
        console.bus().wrong = Wrong::Nothing;
        console.restart().unwrap();
        assert_eq!(console.write(b"again"), 5);
        assert!(console.go_on());
        assert!(console.bus().data.ends_with(b"again"));
    }
}

#[test]
fn a_wild_device_does_no_harm() {
    for seed in 0..1000 {
        let mut device = Simulated::disk(bytes(1 << 15), 512);
        device.wrong = Wrong::Wild(seed);
        let Ok(mut disk) = Disk::start(device, true) else {
            continue;
        };
        let mut data = std::vec![0; 5000 / 512 * 512];
        for _ in 0..4 {
            let _ = finish(&mut disk, 3, Work::Read(&mut data));
            let _ = finish(&mut disk, 3, Work::Write(&data));
        }
        let _ = disk.restart();
        let mut device = Simulated::new(Kind::Console, console::AREA);
        (device.wrong, device.typed) = (Wrong::Wild(seed), bytes(900));
        let Ok(mut console) = Console::start(device) else {
            continue;
        };
        for _ in 0..20 {
            console.write(b"something");
            console.bus().work();
            console.collect(drop);
        }
    }
}
