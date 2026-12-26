// SPDX-License-Identifier: MIT
//! Replays the vectors that `TreeVectors.lean` prints: trees, corrupted ones, and the
//! specification's answers.

use core::fmt;
use core::str::SplitAsciiWhitespace;

use lean_boot_tree::{Finding, Kind, Refusal};

use crate::{ROOM, Read};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/tree.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;
/// The longest tree.
const BYTES: usize = 4096;
/// The words for the most findings.
const WORDS: usize = lean_boot_tree::words(ROOM);
/// The number that stands for the answer to the tree as it was.
const UNCHANGED: u64 = 3;

/// What a finding holds before a reader writes it.
pub(crate) const BLANK: Finding = Finding {
    kind: Kind::Clock,
    name: 0..0,
    start: 0,
    length: 0,
    interrupt: 0,
    flag: false,
    link: 0,
};

/// Why a replay failed.
#[derive(Debug)]
pub(crate) enum Failure {
    /// The vectors are not in their format, or too few.
    Malformed,
    /// The answer that follows this many is not the specification's.
    Differs(usize),
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed => f.write_str("the vectors are not in their format"),
            Self::Differs(agreed) => write!(f, "after {agreed} answers, one differs"),
        }
    }
}

/// The numbers that are left.
#[derive(Clone)]
pub(crate) struct Numbers(SplitAsciiWhitespace<'static>);

impl Numbers {
    /// Those of a text.
    pub(crate) fn of(text: &'static str) -> Self {
        Self(text.split_ascii_whitespace())
    }

    /// Whether any is left.
    pub(crate) fn any_left(&mut self) -> bool {
        self.0.next().is_some()
    }

    /// The next number.
    pub(crate) fn next<N: TryFrom<u64>>(&mut self) -> Result<N, Failure> {
        let number: Option<u64> = self.0.next().and_then(|text| text.parse().ok());
        number
            .and_then(|number| N::try_from(number).ok())
            .ok_or(Failure::Malformed)
    }

    /// Compares an answer with the next one. Reads the next one to its end.
    fn agrees(
        &mut self,
        status: u64,
        answer: Result<&[Finding], Refusal>,
    ) -> Result<bool, Failure> {
        match status {
            0 => {
                let count: usize = self.next()?;
                let mut same = answer.is_ok_and(|found| found.len() == count);
                let mut found = answer.unwrap_or_default().iter();
                for _ in 0..count {
                    let mut expected = [0; 8];
                    for number in &mut expected {
                        *number = self.next()?;
                    }
                    same &= found.next().is_some_and(|f| numbers(f) == expected);
                }
                Ok(same)
            }
            1 => Ok(matches!(answer, Err(Refusal::Malformed))),
            2 => Ok(matches!(answer, Err(Refusal::Full))),
            _ => Err(Failure::Malformed),
        }
    }
}

/// A finding as the numbers of the vectors.
fn numbers(f: &Finding) -> [u64; 8] {
    let kind = match f.kind {
        Kind::Memory => 1,
        Kind::Reserved => 2,
        Kind::Unmapped => 3,
        Kind::Pool => 4,
        Kind::Distributor => 5,
        Kind::CpuInterface => 6,
        Kind::Timer => 7,
        Kind::Psci => 8,
        Kind::Virtio => 9,
        Kind::Uart => 10,
        Kind::Clock => 11,
        Kind::Window => 12,
    };
    let length = f.name.end.saturating_sub(f.name.start);
    [
        kind,
        f.name.start,
        length,
        f.start,
        f.length,
        f.interrupt,
        u64::from(f.flag),
        f.link,
    ]
}

/// A tree of the vectors, with its answer still to be read.
#[derive(Clone)]
struct Tree {
    size: usize,
    bytes: Numbers,
}

impl Tree {
    /// Writes the tree's bytes and returns the numbers that follow, its answer.
    fn load(&self, memory: &mut [u8; BYTES]) -> Result<Numbers, Failure> {
        let mut bytes = self.bytes.clone();
        for byte in memory.get_mut(..self.size).ok_or(Failure::Malformed)? {
            *byte = bytes.next()?;
        }
        Ok(bytes)
    }
}

/// Loads the first tree, and gives its size.
#[cfg(target_os = "none")]
pub(crate) fn first(memory: &mut [u8; BYTES]) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let _: u64 = vectors.next()?;
    let size = vectors.next()?;
    Tree {
        size,
        bytes: vectors,
    }
    .load(memory)?;
    Ok(size)
}

/// Compares a reader's answers with the specification's. Returns how many agreed.
pub(crate) fn replay(read: Read) -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut memory = [0; BYTES];
    let mut agreed: usize = 0;
    // What the words held before must not matter.
    let mut words = [0x5a5a_5a5a_5a5a_5a5a; WORDS];
    let mut found = [BLANK; ROOM];
    let mut read = |tree: &[u8], room: usize, vectors: &mut Numbers, status: u64| {
        let words = words
            .get_mut(..lean_boot_tree::words(room))
            .ok_or(Failure::Malformed)?;
        let found = found.get_mut(..room).ok_or(Failure::Malformed)?;
        let answer = read(tree, words, found);
        let answer = answer.map(|count| found.get(..count).unwrap_or_default());
        vectors.agrees(status, answer)
    };

    let [mut a, mut b, mut c, mut d] = [const { None }; 4];
    if vectors.next::<usize>()? != 4 {
        return Err(Failure::Malformed);
    }
    for tree in [&mut a, &mut b, &mut c, &mut d] {
        let size = vectors.next()?;
        let loaded = Tree {
            size,
            bytes: vectors.clone(),
        };
        vectors = loaded.load(&mut memory)?;
        let status = vectors.next()?;
        let bytes = memory.get(..size).ok_or(Failure::Malformed)?;
        if !read(bytes, ROOM, &mut vectors, status)? {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
        *tree = Some(loaded);
    }
    let trees = [a, b, c, d];

    for _ in 0..vectors.next::<usize>()? {
        let which: usize = vectors.next()?;
        let tree = trees
            .get(which)
            .and_then(Option::as_ref)
            .ok_or(Failure::Malformed)?;
        let mut whole = tree.load(&mut memory)?;
        let size: usize = vectors.next()?;
        let room = vectors.next()?;
        for _ in 0..vectors.next::<usize>()? {
            let at: usize = vectors.next()?;
            *memory.get_mut(at).ok_or(Failure::Malformed)? = vectors.next()?;
        }
        let first = memory.first_chunk().ok_or(Failure::Malformed)?;
        let stated: usize = vectors.next()?;
        if lean_boot_tree::size(*first).unwrap_or(0) != stated {
            return Err(Failure::Differs(agreed));
        }
        let bytes = memory.get(..size).ok_or(Failure::Malformed)?;
        let status = vectors.next()?;
        let same = if status == UNCHANGED {
            let status = whole.next()?;
            read(bytes, room, &mut whole, status)?
        } else {
            read(bytes, room, &mut vectors, status)?
        };
        if !same {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
