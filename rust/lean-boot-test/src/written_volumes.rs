// SPDX-License-Identifier: MIT
//! The reader of FAT volumes written directly in Rust. It exists only to be compared with the
//! proved one, in answers and in instructions; nothing else may use it.

use lean_boot_fat::{DIRECTORY, Next, Place, Root, Run, WINDOW};

use crate::volumes::{Asked, Reads, Shape};

/// A volume.
pub(crate) struct Written {
    bits: u64,
    sector: u64,
    cluster: u64,
    clusters: u64,
    /// The table in use: its first sector, and its sectors.
    table: (u64, u64),
    data: u64,
    root: Root,
}

/// A little-endian number of `N` bytes. A byte outside counts as 0.
fn number<const N: usize>(bytes: &[u8], at: usize) -> u64 {
    let bytes = bytes.get(at..).unwrap_or_default();
    let mut number = [0; 8];
    for (to, from) in number.iter_mut().zip(bytes.iter().take(N)) {
        *to = *from;
    }
    u64::from_le_bytes(number)
}

/// All numbers here come from fields of 32 bits, so sums and products do not saturate.
const fn plus(a: u64, b: u64) -> u64 {
    a.saturating_add(b)
}

const fn times(a: u64, b: u64) -> u64 {
    a.saturating_mul(b)
}

/// How far a chain was followed.
struct Walk {
    cluster: u64,
    index: u64,
    /// The first cluster of the run.
    first: u64,
    from: u64,
    /// The end of a file.
    to: Option<u64>,
}

impl Written {
    /// The value of a cluster's entry, or the number of the part of the table that has it.
    fn entry(&self, cluster: u64, held: Option<(u64, &[u8])>) -> Result<u64, u64> {
        let at = times(cluster, self.bits) >> 3;
        let window = WINDOW as u64;
        let (part, at) = (at.div_euclid(window), at.rem_euclid(window));
        let table = held.filter(|(number, _)| *number == part).ok_or(part)?.1;
        let at = usize::try_from(at).unwrap_or(usize::MAX);
        Ok(match self.bits {
            32 => number::<4>(table, at) & 0xfff_ffff,
            16 => number::<2>(table, at),
            _ if cluster & 1 == 1 => number::<2>(table, at) >> 4,
            _ => number::<2>(table, at) & 0xfff,
        })
    }

    /// The run of a walk up to a byte.
    fn run(&self, walk: &Walk, to: u64) -> Next {
        let bytes = to.saturating_sub(walk.from);
        let inside = walk.from.checked_rem(self.cluster).unwrap_or(0);
        let skip = inside.checked_rem(self.sector).unwrap_or(0);
        let start = times(walk.first.saturating_sub(2), self.cluster);
        let sector = plus(start, inside).checked_div(self.sector).unwrap_or(0);
        Next::Run(Run {
            sector: plus(self.data, sector),
            sectors: plus(skip, bytes).div_ceil(self.sector),
            skip,
            bytes,
        })
    }

    /// The next step of a walk, and whether it was the last.
    fn next(&self, walk: &mut Walk, held: Option<(u64, &[u8])>) -> (Next, bool) {
        let end = match self.bits {
            32 => 0xfff_fff8,
            16 => 0xfff8,
            _ => 0xff8,
        };
        loop {
            let stop = times(plus(walk.index, 1), self.cluster);
            let known = (2..plus(self.clusters, 2)).contains(&walk.cluster);
            if !known || walk.to.is_none() && stop > DIRECTORY {
                return (Next::Refused, true);
            }
            if let Some(to) = walk.to.filter(|to| *to <= stop) {
                return (self.run(walk, to), true);
            }
            let next = match self.entry(walk.cluster, held) {
                Ok(next) => next,
                Err(number) => {
                    let one = (WINDOW as u64).checked_div(self.sector).unwrap_or(0);
                    let before = times(number, one);
                    let (first, sectors) = self.table;
                    let sectors = one.min(sectors.saturating_sub(before));
                    let sector = plus(first, before);
                    return (
                        Next::Table {
                            number,
                            sector,
                            sectors,
                        },
                        false,
                    );
                }
            };
            if walk.to.is_none() && end <= next {
                return (self.run(walk, stop), true);
            }
            let follows = next == plus(walk.cluster, 1);
            let answer = (stop > walk.from && !follows).then(|| self.run(walk, stop));
            if stop <= walk.from || !follows {
                walk.first = next;
            }
            (walk.cluster, walk.index) = (next, plus(walk.index, 1));
            if let Some(answer) = answer {
                walk.from = stop;
                return (answer, false);
            }
        }
    }

    /// Starts a walk. `None` if there is nothing to read.
    fn start(&self, asked: Asked) -> Result<Walk, Place> {
        let low = |x: u64| x & 0xffff_ffff;
        let (at, from, to) = match asked {
            Asked::Directory(first) => {
                let cluster = low(first);
                (Place { cluster, index: 0 }, 0, None)
            }
            Asked::File {
                first,
                size,
                from,
                offset,
                length,
            } => {
                let start = Place {
                    cluster: low(first),
                    index: 0,
                };
                let to = plus(offset, length).min(low(size));
                if to <= offset {
                    return Err(start);
                }
                let near = from.index <= offset.checked_div(self.cluster).unwrap_or(0);
                let cluster = low(from.cluster);
                let from = Place { cluster, ..from };
                (if near { from } else { start }, offset, Some(to))
            }
        };
        Ok(Walk {
            cluster: at.cluster,
            index: at.index,
            first: at.cluster,
            from,
            to,
        })
    }
}

impl Reads for Written {
    fn open(b: &[u8], blocks: u64) -> Option<Self> {
        let sector = number::<2>(b, 11);
        let (each, reserved, fats) = (number::<1>(b, 13), number::<2>(b, 14), number::<1>(b, 16));
        let root_bytes = times(number::<2>(b, 17), 32);
        let (short_total, short_size) = (number::<2>(b, 19), number::<2>(b, 22));
        let wide = short_size == 0;
        let size = if wide { number::<4>(b, 36) } else { short_size };
        let total = if short_total == 0 {
            number::<4>(b, 32)
        } else {
            short_total
        };
        let good = matches!(sector, 512 | 1024 | 2048 | 4096) && sector == b.len() as u64;
        if !good || number::<2>(b, 510) != 0xaa55 || !each.is_power_of_two() || reserved == 0 {
            return None;
        }
        if root_bytes.checked_rem(sector) != Some(0) {
            return None;
        }
        let root_sectors = root_bytes.checked_div(sector)?;
        let root = plus(reserved, times(fats, size));
        let data = plus(root, root_sectors);
        let clusters = total.checked_sub(data)?.checked_div(each)?;
        let bits = match clusters {
            _ if wide => 32,
            0..4085 => 12,
            _ => 16,
        };
        let flags = number::<2>(b, 40);
        let active = if wide && flags & 0x80 != 0 {
            flags & 15
        } else {
            0
        };
        let most = if wide { 0xfff_fff5 } else { 65525 };
        let covered = times(plus(clusters, 2), bits) <= times(times(size, sector), 8);
        if total > blocks || clusters == 0 || clusters >= most || active >= fats || !covered {
            return None;
        }
        let first = number::<4>(b, 44);
        let root = match (wide, root_sectors) {
            (true, 0) if (2..plus(clusters, 2)).contains(&first) => Root::Chain(first),
            (false, 1..) => Root::Fixed {
                sector: root,
                sectors: root_sectors,
            },
            _ => return None,
        };
        Some(Self {
            bits,
            sector,
            cluster: times(each, sector),
            clusters,
            table: (plus(reserved, times(active, size)), size),
            data,
            root,
        })
    }

    fn shape(&self) -> Shape {
        let numbers = [self.bits, self.sector, self.cluster, self.clusters];
        (numbers, self.root)
    }

    fn read<'t>(
        &mut self,
        asked: Asked,
        mut step: impl FnMut(Next) -> Option<Option<(u64, &'t [u8])>>,
    ) -> Option<Place> {
        let mut walk = match self.start(asked) {
            Ok(walk) => walk,
            Err(place) => {
                step(Next::Finished)?;
                return Some(place);
            }
        };
        let mut held = None;
        loop {
            let (next, last) = self.next(&mut walk, held);
            if let Some(part) = step(next)? {
                held = Some(part);
            }
            if last {
                if next != Next::Refused {
                    step(Next::Finished)?;
                }
                let Walk { cluster, index, .. } = walk;
                return Some(Place { cluster, index });
            }
        }
    }
}
