// SPDX-License-Identifier: MIT
//! UEFI's variables.
//!
//! The store is kept by Lean code, `LeanBoot.Variables.Impl`, that `build.rs` compiles and
//! links. It is proved to do what `LeanBoot.Variables.Spec` says, and so to keep every promise
//! of `LeanBoot.Variables.Promise`: a read finds what was written last, the store never holds
//! more than its size, and once boot services end only a variable can change that both lasts over a
//! restart and stays for the operating system. This crate decides nothing: it holds the words of the
//! store and gives the answers types.
//!
//! The proof is about words that only these calls have written. [`Store`] holds the caller to
//! that.

#![no_std]
#![allow(unsafe_code)]

/// The linked calls, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words the core keeps for itself, before those of the variables.
const OWN: usize = 32;
/// Words of a variable before its name.
const HEAD: usize = 5;

/// How many words the firmware keeps for the store.
pub const WORDS: usize = OWN + 12_288;

/// Names a vendor: the two halves of an `EFI_GUID`, as little-endian numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vendor(pub u64, pub u64);

/// Why a write is refused. Nothing has changed then.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// There is no such variable to take away.
    Missing,
    /// It has other attributes.
    Different,
    /// It is too large, or there is no room for it.
    Full,
    /// Boot services have ended, and the variable that is there, or the new one, does not both last and
    /// stay for the operating system.
    Ended,
}

/// How many bytes the variables take. A variable takes 40 bytes, and those of its name and of its
/// data, each up to a multiple of eight.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Space {
    /// All may take so many.
    pub capacity: u64,
    /// One may take so many.
    pub largest: u64,
    /// They do take so many.
    pub used: u64,
}

impl Space {
    /// How many bytes the name and the data of one variable may have together, whatever is lost
    /// where each goes up to a multiple of eight.
    #[must_use]
    pub const fn for_one(&self) -> u64 {
        // A name has an even number of bytes, so the two lose 13 at most. All of them take a
        // multiple of eight, and so it is enough to keep one more word.
        const KEPT: u64 = 8 * (HEAD as u64 + 1);
        self.largest.saturating_sub(KEPT)
    }
}

/// The store. It starts with [`Store::start`].
#[derive(Debug)]
#[repr(transparent)]
pub struct Store<const W: usize>([u64; W]);

/// A variable that was found.
#[derive(Clone, Copy, Debug)]
pub struct Variable<'s>(&'s [u64]);

/// Bytes that are kept in words.
#[derive(Clone, Copy, Debug)]
pub struct Bytes<'s> {
    words: &'s [u64],
    length: usize,
}

impl<'s> Bytes<'s> {
    /// So many from the start of some words on.
    #[must_use]
    pub const fn of(words: &'s [u64], length: usize) -> Self {
        Self { words, length }
    }

    /// How many there are.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.length
    }

    /// Whether there are none.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.length == 0
    }

    /// The bytes as they lie in memory.
    #[must_use]
    pub fn as_slice(&self) -> &'s [u8] {
        const {
            assert!(cfg!(target_endian = "little"));
        }
        let length = self.length.min(size_of_val(self.words));
        // SAFETY: so many bytes are in the words, which are borrowed for as long as the bytes are.
        unsafe { core::slice::from_raw_parts(self.words.as_ptr().cast(), length) }
    }

    /// Each of them.
    pub fn iter(&self) -> impl Iterator<Item = u8> + use<'s> {
        let bytes = self.words.iter().flat_map(|word| word.to_le_bytes());
        bytes.take(self.length)
    }
}

impl<'s> Variable<'s> {
    /// One of its first words.
    fn head(&self, i: usize) -> u64 {
        self.0.get(i).copied().unwrap_or(0)
    }

    /// The number in one of its first words, as a length.
    fn length(&self, i: usize) -> usize {
        usize::try_from(self.head(i)).unwrap_or(0)
    }

    /// Whose it is.
    #[must_use]
    pub fn vendor(&self) -> Vendor {
        Vendor(self.head(0), self.head(1))
    }

    /// Its attributes.
    #[must_use]
    pub fn attributes(&self) -> u64 {
        self.head(4)
    }

    /// The bytes of its name.
    #[must_use]
    pub fn name(&self) -> Bytes<'s> {
        Bytes {
            words: self.0.get(HEAD..).unwrap_or_default(),
            length: self.length(2),
        }
    }

    /// What it holds.
    #[must_use]
    pub fn data(&self) -> Bytes<'s> {
        let at = HEAD.saturating_add(self.length(2).div_ceil(8));
        Bytes {
            words: self.0.get(at..).unwrap_or_default(),
            length: self.length(3),
        }
    }
}

// Each call below keeps these promises, which its `SAFETY` comment refers to.
//
// The core loads only from the bytes it is given and touches only the `W` words, of which there
// are 32 or more, and any of its calls may be made on any words. All that is proved in Lean. It
// keeps no pointer, and nobody else can reach the words meanwhile.

impl<const W: usize> Store<W> {
    /// Does not compile unless there are enough words for the cores, and no more than the proofs allow.
    const ENOUGH: () = assert!(OWN <= W && W < 1 << 56 && size_of::<usize>() == size_of::<u64>());

    /// Words that hold nothing yet. All of them are 0.
    #[must_use]
    pub const fn new() -> Self {
        Self([0; W])
    }

    /// The store that some words hold, once it was started.
    pub const fn within(words: &mut [u64; W]) -> &mut Self {
        // SAFETY: the type is transparent.
        unsafe { &mut *core::ptr::from_mut(words).cast() }
    }

    /// Makes the store an empty one. Its words may have held anything.
    pub fn start(&mut self) {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_variables_start(w, p) };
    }

    /// How many words there are, and a pointer to them. There are always enough for the core, and
    /// fewer than the proof allows.
    fn give(&mut self) -> (u64, *mut u64) {
        const { Self::ENOUGH }
        (W as u64, self.0.as_mut_ptr())
    }

    /// One of the first words.
    const fn read<const I: usize>(&self) -> u64 {
        const {
            assert!(I < OWN && OWN <= W);
        }
        #[allow(clippy::indexing_slicing)]
        self.0[I]
    }

    /// The words, for the core that saves variables. Whatever they hold, no call touches any others.
    ///
    /// Like the calls of this crate, that one may rely on the number of words, so a store with too few has none to give:
    ///
    /// ```
    /// lean_boot_variables::Store::<32>::new().words();
    /// ```
    ///
    /// ```compile_fail
    /// lean_boot_variables::Store::<31>::new().words();
    /// ```
    pub const fn words(&mut self) -> &mut [u64; W] {
        const { Self::ENOUGH }
        &mut self.0
    }

    /// The variable at the place that the core has left.
    #[must_use]
    pub fn found(&self) -> Variable<'_> {
        let at = usize::try_from(self.read::<1>()).unwrap_or(usize::MAX);
        let words = self.0.get(OWN.saturating_add(at)..);
        Variable(words.unwrap_or_default())
    }

    /// Writes a variable, or takes it away if there are no bytes. With `more`, the bytes go after
    /// those that are there.
    ///
    /// # Errors
    ///
    /// Nothing was written.
    pub fn set(
        &mut self,
        vendor: Vendor,
        name: &[u8],
        attributes: u64,
        data: &[u8],
        more: bool,
    ) -> Result<(), Refusal> {
        let (w, p) = self.give();
        let (n, name) = (name.len() as u64, name.as_ptr());
        let (d, data) = (data.len() as u64, data.as_ptr());
        let (Vendor(a, b), more) = (vendor, more.into());
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_variables_set(n, d, w, a, b, attributes, more, name, data, p) };
        match self.read::<0>() {
            0 => Ok(()),
            1 => Err(Refusal::Missing),
            2 => Err(Refusal::Different),
            3 => Err(Refusal::Full),
            _ => Err(Refusal::Ended),
        }
    }

    /// The variable with a name, if it can be seen.
    pub fn find(&mut self, vendor: Vendor, name: &[u8]) -> Option<Variable<'_>> {
        let (w, p) = self.give();
        let (n, name) = (name.len() as u64, name.as_ptr());
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_variables_find(n, w, vendor.0, vendor.1, name, p) };
        (self.read::<0>() == 0).then(|| self.found())
    }

    /// The variable after the one with a name, or the first one if the name is empty. The outer
    /// `None` says that there is none with this name.
    #[allow(clippy::option_option)]
    pub fn next(&mut self, vendor: Vendor, name: &[u8]) -> Option<Option<Variable<'_>>> {
        let (w, p) = self.give();
        let (n, name) = (name.len() as u64, name.as_ptr());
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_variables_next(n, w, vendor.0, vendor.1, name, p) };
        (self.read::<0>() == 0).then(|| (self.read::<4>() == 1).then(|| self.found()))
    }

    /// Boot services end.
    pub fn close(&mut self) {
        let (w, p) = self.give();
        // SAFETY: the words are the core's alone, as said above.
        unsafe { linked::lean_boot_variables_close(w, p) };
    }

    /// How much room there is.
    #[must_use]
    pub fn space(&self) -> Space {
        let room = (W as u64).saturating_sub(OWN as u64);
        let largest = room / 3;
        Space {
            capacity: room.saturating_sub(largest).saturating_mul(8),
            largest: largest.saturating_mul(8),
            used: self.read::<2>().saturating_mul(8),
        }
    }
}

impl<const W: usize> Default for Store<W> {
    fn default() -> Self {
        Self::new()
    }
}
