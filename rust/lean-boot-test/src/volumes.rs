// SPDX-License-Identifier: MIT
//! Replays the vectors that `FatVectors.lean` prints: FAT volumes, corrupted ones, and the
//! specification's answers, with every step of reading a file or a directory.

use lean_boot_fat::{Next, Place, Root, Run, Volume, WINDOW};

use crate::partitions::Block;
use crate::replay::{Failure, Numbers};

/// The vectors, as decimal numbers with white space between them.
const VECTORS: &str = include_str!(concat!(env!("OUT_DIR"), "/volumes.vectors"));
/// The fewest answers that must be compared.
const FEWEST: usize = 4000;
/// The volumes.
const VOLUMES: usize = 4;
/// The most bytes of a table.
const TABLE: usize = 12_288;

/// What is read: a file or a directory.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Asked {
    /// A part of a file.
    File {
        first: u64,
        size: u64,
        from: Place,
        offset: u64,
        length: u64,
    },
    /// A directory from its first cluster on.
    Directory(u64),
}

/// What is known of a volume: bits, bytes of a sector and of a cluster, clusters, and the root.
pub(crate) type Shape = ([u64; 4], Root);

/// A reader of volumes to replay.
pub(crate) trait Reads: Sized {
    /// Reads the first sector.
    fn open(sector: &[u8], blocks: u64) -> Option<Self>;
    /// What it says.
    fn shape(&self) -> Shape;
    /// Reads something, and gives each step with the part of the table that it asks for. `step`
    /// answers with that part, or `None` to give up. Gives the place that was reached.
    fn read<'t>(
        &mut self,
        asked: Asked,
        step: impl FnMut(Next) -> Option<Option<(u64, &'t [u8])>>,
    ) -> Option<Place>;
}

impl Reads for Volume {
    fn open(sector: &[u8], blocks: u64) -> Option<Self> {
        Self::open(sector, blocks)
    }

    fn shape(&self) -> Shape {
        let numbers = [self.bits(), self.sector(), self.cluster(), self.clusters()];
        (numbers, self.root())
    }

    fn read<'t>(
        &mut self,
        asked: Asked,
        mut step: impl FnMut(Next) -> Option<Option<(u64, &'t [u8])>>,
    ) -> Option<Place> {
        let mut walk = match asked {
            Asked::File {
                first,
                size,
                from,
                offset,
                length,
            } => self.file(first, size, Some(from), offset, length),
            Asked::Directory(first) => self.directory(first),
        };
        let mut held = None;
        loop {
            let next = walk.next(held);
            if let Some(part) = step(next)? {
                held = Some(part);
            }
            if matches!(next, Next::Finished | Next::Refused) {
                return Some(walk.place());
            }
        }
    }
}

/// A volume of the vectors.
pub(crate) struct Image {
    /// Its first sector.
    pub(crate) boot: Block<4096>,
    /// Its allocation table.
    pub(crate) table: Block<TABLE>,
}

impl Image {
    fn read(vectors: &mut Numbers) -> Result<Self, Failure> {
        Ok(Self {
            boot: Block::read(vectors)?,
            table: Block::read(vectors)?,
        })
    }
}

/// The parts of a table, by their numbers.
pub(crate) fn part(table: &[u8], number: u64) -> Option<(u64, &[u8])> {
    let parts = usize::try_from(number).ok()?;
    Some((number, table.chunks(WINDOW).nth(parts)?))
}

/// The second volume of the vectors, which is FAT16.
#[cfg(target_os = "none")]
pub(crate) fn second() -> Result<Image, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    Image::read(&mut vectors)?;
    Image::read(&mut vectors)
}

/// The size of each volume, as in `FatVectors.lean`.
pub(crate) const BLOCKS: [u64; VOLUMES] = [2027, 20_100, 24_056, 160_039];

/// Whether a first sector is read as the vectors say.
fn opens<R: Reads>(sector: &[u8], vectors: &mut Numbers) -> Result<bool, Failure> {
    let volume = R::open(sector, vectors.next()?);
    if vectors.next::<u64>()? != 0 {
        return Ok(volume.is_none());
    }
    let (bits, sector, cluster) = (vectors.next()?, vectors.next()?, vectors.next()?);
    let (start, sectors) = (vectors.next()?, vectors.next()?);
    let (clusters, first) = (vectors.next()?, vectors.next()?);
    let root = if sectors == 0 {
        Root::Chain(first)
    } else {
        Root::Fixed {
            sector: start,
            sectors,
        }
    };
    let expected = ([bits, sector, cluster, clusters], root);
    Ok(volume.is_some_and(|volume| volume.shape() == expected))
}

/// Whether a file or a directory is read as the vectors say.
fn walks<R: Reads>(volume: &mut R, table: &[u8], vectors: &mut Numbers) -> Result<bool, Failure> {
    let asked = if vectors.next::<u64>()? == 1 {
        Asked::Directory(vectors.next()?)
    } else {
        let (first, size) = (vectors.next()?, vectors.next()?);
        let (index, cluster) = (vectors.next()?, vectors.next()?);
        Asked::File {
            first,
            size,
            from: Place { cluster, index },
            offset: vectors.next()?,
            length: vectors.next()?,
        }
    };
    let (mut same, mut left, mut malformed) = (true, true, false);
    let mut place = None;
    let mut expected = || -> Result<Option<Next>, Failure> {
        Ok(Some(match vectors.next::<u64>()? {
            0 => Next::Run(Run {
                sector: vectors.next()?,
                sectors: vectors.next()?,
                skip: vectors.next()?,
                bytes: vectors.next()?,
            }),
            1 => Next::Table {
                number: vectors.next()?,
                sector: vectors.next()?,
                sectors: vectors.next()?,
            },
            2 => {
                let (cluster, index) = (vectors.next()?, vectors.next()?);
                place = Some(Place { cluster, index });
                Next::Finished
            }
            3 => Next::Refused,
            // There is more, and the vectors stop here.
            4 => return Ok(None),
            _ => return Err(Failure::Malformed),
        }))
    };
    let reached = volume.read(asked, |next| {
        if !same || !left {
            return None;
        }
        match expected() {
            Ok(Some(expected)) => same = next == expected,
            Ok(None) => {
                left = false;
                return None;
            }
            Err(_) => {
                malformed = true;
                return None;
            }
        }
        Some(match next {
            Next::Table { number, .. } if same => part(table, number),
            _ => None,
        })
    });
    if malformed {
        return Err(Failure::Malformed);
    }
    Ok(same && place.is_none_or(|place| reached == Some(place)))
}

/// Compares a reader's answers with the specification's. Returns how many agreed.
#[inline(never)]
pub(crate) fn replay<R: Reads>() -> Result<usize, Failure> {
    let mut vectors = Numbers::of(VECTORS);
    let v = &mut vectors;
    let mut images = [
        Image::read(v)?,
        Image::read(v)?,
        Image::read(v)?,
        Image::read(v)?,
    ];
    let mut agreed: usize = 0;
    loop {
        let question: u64 = v.next()?;
        if question == 0 {
            break;
        }
        let which: usize = v.next()?;
        let image = images.get_mut(which).ok_or(Failure::Malformed)?;
        let same = if question == 1 {
            image.boot.changed(v, opens::<R>)
        } else {
            let blocks = BLOCKS.get(which).ok_or(Failure::Malformed)?;
            let volume = R::open(image.boot.get(), *blocks);
            let mut volume = volume.ok_or(Failure::Differs(agreed))?;
            let table = &mut image.table;
            table.changed(v, |table, v| walks(&mut volume, table, v))
        };
        if !same? {
            return Err(Failure::Differs(agreed));
        }
        agreed = agreed.saturating_add(1);
    }
    if agreed < FEWEST || vectors.any_left() {
        return Err(Failure::Malformed);
    }
    Ok(agreed)
}
