// SPDX-License-Identifier: MIT
//! Replays the vectors that `ProgramVectors.lean` prints: programs, corrupted ones, and the
//! specification's answers, with every word to relocate.

use lean_boot_loader::{Access, Next, Part, Program, Refusal, words};

use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/programs.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;
/// The longest program.
pub(crate) const BYTES: usize = 2048;
/// The most parts of a program.
const ROOM: usize = 6;

/// A program that was read, and can be asked for its words to relocate.
pub(crate) trait Reads {
    /// Pages, start, address, and kind.
    fn numbers(&self) -> [u64; 5];
    /// What to copy.
    fn parts(&self) -> impl Iterator<Item = Part>;
    /// The next word to relocate.
    fn next_word(&mut self) -> Next;
}

/// A loader to replay.
pub(crate) trait Opens {
    /// What it reads.
    type Program<'f, 'w, const W: usize>: Reads;
    /// Reads the headers and the sections. `W` words are enough for the parts there may be.
    fn open<'f, 'w, const W: usize>(
        file: &'f [u8],
        words: &'w mut [u64; W],
    ) -> Result<Self::Program<'f, 'w, W>, Refusal>;
}

/// The linked loader.
pub(crate) struct Linked;

impl Opens for Linked {
    type Program<'f, 'w, const W: usize> = Program<'f, 'w, W>;
    fn open<'f, 'w, const W: usize>(
        file: &'f [u8],
        words: &'w mut [u64; W],
    ) -> Result<Program<'f, 'w, W>, Refusal> {
        lean_boot_loader::open(file, words)
    }
}

impl<const W: usize> Reads for Program<'_, '_, W> {
    fn numbers(&self) -> [u64; 5] {
        [
            self.pages(),
            self.entry(),
            self.base(),
            self.subsystem(),
            self.align(),
        ]
    }
    fn parts(&self) -> impl Iterator<Item = Part> {
        Self::parts(self)
    }
    fn next_word(&mut self) -> Next {
        Self::next_word(self)
    }
}

/// The number of a refusal.
const fn status(refusal: Refusal) -> u64 {
    match refusal {
        Refusal::Foreign => 1,
        Refusal::Malformed => 2,
        Refusal::WritableCode => 3,
        Refusal::TooMany => 4,
    }
}

/// A file of the vectors.
#[derive(Clone)]
struct File {
    size: usize,
    bytes: Numbers,
}

impl File {
    /// Writes its bytes and returns the numbers that follow, its answer.
    fn load(&self, memory: &mut [u8; BYTES]) -> Result<Numbers, Failure> {
        let mut bytes = self.bytes.clone();
        for byte in memory.get_mut(..self.size).ok_or(Failure::Malformed)? {
            *byte = bytes.next()?;
        }
        Ok(bytes)
    }
}

/// Loads the first program, and gives its size.
#[cfg(target_os = "none")]
pub(crate) fn first(memory: &mut [u8; BYTES]) -> Result<usize, Failure> {
    let mut bytes = Numbers::of(VECTORS);
    let _: u64 = bytes.next()?;
    let size = bytes.next()?;
    File { size, bytes }.load(memory)?;
    Ok(size)
}

/// Whether an answer is the next one of the vectors. Reads that one to its end.
fn agrees<O: Opens, const W: usize>(file: &[u8], vectors: &mut Numbers) -> Result<bool, Failure> {
    // What the words held before must not matter.
    let mut words = [0x5a5a_5a5a_5a5a_5a5a; W];
    let answer = O::open(file, &mut words);
    let expected = vectors.next::<u64>()?;
    if expected != 0 {
        return Ok(answer.is_err_and(|refusal| status(refusal) == expected));
    }
    let numbers: [u64; 5] = [
        vectors.next()?,
        vectors.next()?,
        vectors.next()?,
        vectors.next()?,
        vectors.next()?,
    ];
    let mut answer = answer.ok();
    let mut same = answer.as_ref().is_some_and(|p| p.numbers() == numbers);
    let count: usize = vectors.next()?;
    same &= answer.as_ref().is_some_and(|p| p.parts().count() == count);
    for i in 0..count {
        let part = Part {
            source: vectors.next()?,
            length: vectors.next()?,
            first: vectors.next()?,
            pages: vectors.next()?,
            access: match vectors.next::<u64>()? {
                0 => Access::Constants,
                1 => Access::Data,
                2 => Access::Code,
                _ => return Err(Failure::Malformed),
            },
        };
        same &= answer.as_ref().and_then(|p| p.parts().nth(i)) == Some(part);
    }
    let mut next = || answer.as_mut().map(Reads::next_word);
    for _ in 0..vectors.next::<usize>()? {
        same &= next() == Some(Next::Word(vectors.next()?));
    }
    let last = match vectors.next::<u64>()? {
        1 => Next::Finished,
        2 => Next::Malformed,
        _ => return Err(Failure::Malformed),
    };
    // Asking again after the last answer gives the same one.
    Ok(same && next() == Some(last) && next() == Some(last))
}

/// Compares a loader's answers with the specification's. Returns how many agreed.
pub(crate) fn replay<O: Opens>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let mut memory = [0; BYTES];
    let mut agreed: usize = 0;
    let mut check = |file: &[u8], room: usize, vectors: &mut Numbers| {
        let same = match room {
            0 => agrees::<O, { words(0) }>(file, vectors),
            1 => agrees::<O, { words(1) }>(file, vectors),
            2 => agrees::<O, { words(2) }>(file, vectors),
            3 => agrees::<O, { words(3) }>(file, vectors),
            4 => agrees::<O, { words(4) }>(file, vectors),
            5 => agrees::<O, { words(5) }>(file, vectors),
            ROOM => agrees::<O, { words(ROOM) }>(file, vectors),
            _ => Err(Failure::Malformed),
        };
        if !same? {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
        Ok(())
    };

    let [mut a, mut b, mut c] = [const { None }; 3];
    if vectors.next::<usize>()? != 3 {
        return Err(Failure::Malformed);
    }
    for file in [&mut a, &mut b, &mut c] {
        let size = vectors.next()?;
        let loaded = File {
            size,
            bytes: vectors.clone(),
        };
        vectors = loaded.load(&mut memory)?;
        let bytes = memory.get(..size).ok_or(Failure::Malformed)?;
        check(bytes, ROOM, &mut vectors)?;
        *file = Some(loaded);
    }
    let files = [a, b, c];

    for _ in 0..vectors.next::<usize>()? {
        let which: usize = vectors.next()?;
        let file = files.get(which).and_then(Option::as_ref);
        file.ok_or(Failure::Malformed)?.load(&mut memory)?;
        let size: usize = vectors.next()?;
        let room = vectors.next()?;
        for _ in 0..vectors.next::<usize>()? {
            let at: usize = vectors.next()?;
            *memory.get_mut(at).ok_or(Failure::Malformed)? = vectors.next()?;
        }
        let bytes = memory.get(..size).ok_or(Failure::Malformed)?;
        check(bytes, room, &mut vectors)?;
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
