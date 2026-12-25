// SPDX-License-Identifier: MIT
//! The program loader written directly in Rust. It exists only to be compared with the
//! proved one, in answers and in instructions; nothing else may use it.

use lean_boot_loader::{Access, Next, Part, Refusal};

use crate::programs::{Opens, Reads};

/// The most parts of a program here.
const PARTS: usize = 6;
/// The bytes of a page.
const PAGE: u64 = 4096;

/// A program that was read.
pub(crate) struct Read<'f> {
    file: &'f [u8],
    numbers: [u64; 5],
    parts: [Part; PARTS],
    count: usize,
    /// In the table of relocations: what is read next, the end of its block, the end of the
    /// table, and the address that the block's entries count from.
    at: u64,
    stop: u64,
    last: u64,
    page: u64,
}

/// `N` bytes of the file. A byte outside counts as 0.
fn bytes<const N: usize>(file: &[u8], at: u64) -> [u8; N] {
    let mut bytes = [0; N];
    let from = usize::try_from(at).ok().and_then(|at| file.get(at..));
    for (to, from) in bytes.iter_mut().zip(from.unwrap_or_default()) {
        *to = *from;
    }
    bytes
}

fn half(file: &[u8], at: u64) -> u64 {
    u64::from(u16::from_le_bytes(bytes(file, at)))
}

fn word(file: &[u8], at: u64) -> u64 {
    u64::from(u32::from_le_bytes(bytes(file, at)))
}

/// Offsets here come from 32-bit fields and small tables, so sums do not saturate.
const fn plus(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

const fn pages(bytes: u64) -> u64 {
    bytes.div_ceil(PAGE)
}

/// Reads the section whose header is at `at`, after parts that end at page `stop` in a
/// program of `most` pages.
fn section(file: &[u8], at: u64, stop: u64, most: u64) -> Result<Part, Refusal> {
    let [stated, address, raw, place, flags] =
        [8, 12, 16, 20, 36].map(|field| word(file, plus(at, field)));
    let size = if stated == 0 { raw } else { stated };
    let length = raw.min(size);
    let (written, executed) = (flags >> 31 & 1 == 1, flags >> 29 & 1 == 1);
    if size == 0 {
        return Ok(Part {
            source: 0,
            length: 0,
            first: stop,
            pages: 0,
            access: Access::Constants,
        });
    }
    if written && executed {
        return Err(Refusal::WritableCode);
    }
    let first = address >> 12;
    let in_file = length == 0 || plus(place, length) <= file.len() as u64;
    if address % PAGE != 0 || first < stop || plus(first, pages(size)) > most || !in_file {
        return Err(Refusal::Malformed);
    }
    Ok(Part {
        source: if length == 0 { 0 } else { place },
        length,
        first,
        pages: pages(size),
        access: match (written, executed) {
            (true, _) => Access::Data,
            (_, true) => Access::Code,
            _ => Access::Constants,
        },
    })
}

/// Reads the headers and the sections of a program with room for so many parts.
fn open(file: &[u8], room: usize) -> Result<Read<'_>, Refusal> {
    let signature = word(file, 0x3c);
    let optional = plus(signature, 24);
    let field = |at| word(file, plus(optional, at));
    let count = half(file, plus(signature, 6));
    let optional_size = half(file, plus(signature, 20));
    let (size, headers) = (field(56), field(60));
    let subsystem = half(file, plus(optional, 68));
    if half(file, 0) != 0x5a4d
        || word(file, signature) != 0x4550
        || half(file, plus(signature, 4)) != 0xaa64
        || half(file, optional) != 0x20b
        || half(file, plus(signature, 22)) & 1 == 1
        || !matches!(subsystem, 10 | 11)
    {
        return Err(Refusal::Foreign);
    }
    let relocated = field(108) > 5;
    let table = plus(optional, optional_size);
    if optional_size < 112
        || relocated && optional_size < 160
        || headers < plus(table, count.saturating_mul(40))
        || (file.len() as u64) < headers
        || pages(size) < pages(headers)
    {
        return Err(Refusal::Malformed);
    }
    let parts_ = usize::try_from(count).unwrap_or(usize::MAX);
    if parts_ >= room {
        return Err(Refusal::TooMany);
    }
    let entry = field(16);
    let (address, length) = if relocated {
        (field(152), field(156))
    } else {
        (0, 0)
    };
    let first = Part {
        source: 0,
        length: headers,
        first: 0,
        pages: pages(headers),
        access: Access::Constants,
    };
    let mut parts = [first; PARTS];
    let mut read = first;
    let (mut starts, mut place) = (false, None);
    for (to, i) in parts.iter_mut().zip(0..=count) {
        if let Some(i) = i.checked_sub(1) {
            let header = plus(table, i.saturating_mul(40));
            read = section(file, header, plus(read.first, read.pages), pages(size))?;
        }
        *to = read;
        let page = entry >> 12;
        starts |= read.access == Access::Code
            && read.first <= page
            && page < plus(read.first, read.pages);
        let start = read.first << 12;
        if start <= address && plus(address, length) <= plus(start, read.length) {
            place = Some(plus(read.source, address.saturating_sub(start)));
        }
    }
    if entry % 4 != 0 || !starts {
        return Err(Refusal::Malformed);
    }
    let at = match place {
        _ if length == 0 => 0,
        Some(place) => place,
        None => return Err(Refusal::Malformed),
    };
    Ok(Read {
        file,
        numbers: [
            pages(size),
            entry,
            plus(field(24), field(28) << 32),
            subsystem,
            pages(field(32)),
        ],
        parts,
        count: parts_.saturating_add(1),
        at,
        stop: at,
        last: plus(at, length),
        page: 0,
    })
}

impl Reads for Read<'_> {
    fn numbers(&self) -> [u64; 5] {
        self.numbers
    }

    fn parts(&self) -> impl Iterator<Item = Part> {
        self.parts.iter().take(self.count).copied()
    }

    fn next_word(&mut self) -> Next {
        loop {
            if self.at == self.stop {
                if self.at == self.last {
                    return Next::Finished;
                }
                let size = word(self.file, plus(self.at, 4));
                if size < 8 || !size.is_multiple_of(2) || plus(self.at, size) > self.last {
                    return Next::Malformed;
                }
                self.page = word(self.file, self.at);
                self.stop = plus(self.at, size);
                self.at = plus(self.at, 8);
                continue;
            }
            let entry = half(self.file, self.at);
            let offset = plus(self.page, entry & 0xfff);
            let [pages, ..] = self.numbers;
            match entry >> 12 {
                0 => self.at = plus(self.at, 2),
                10 if plus(offset, 8) <= pages << 12 => {
                    self.at = plus(self.at, 2);
                    return Next::Word(offset);
                }
                _ => return Next::Malformed,
            }
        }
    }
}

/// The loader written in Rust.
pub(crate) struct Written;

impl Opens for Written {
    type Program<'f, 'w, const W: usize> = Read<'f>;
    fn open<'f, const W: usize>(file: &'f [u8], _: &mut [u64; W]) -> Result<Read<'f>, Refusal> {
        const OWN: usize = lean_boot_loader::words(0);
        open(file, W.saturating_sub(OWN) >> 2)
    }
}
