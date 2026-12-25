// SPDX-License-Identifier: MIT
//! A line of things that wait for their turn, with room for a fixed number.

/// At most `N` things. The first that came is the first to go.
#[derive(Clone, Debug)]
pub struct Line<T, const N: usize> {
    places: [Option<T>; N],
    /// Where the first one is.
    first: usize,
}

impl<T: Copy, const N: usize> Default for Line<T, N> {
    fn default() -> Self {
        Self {
            places: [None; N],
            first: 0,
        }
    }
}

impl<T: Copy, const N: usize> Line<T, N> {
    /// Puts one at the end. If there is no room, it is lost, and the answer is `false`.
    pub fn push(&mut self, new: T) -> bool {
        let (later, earlier) = self.places.split_at_mut(self.first.min(N));
        let mut places = earlier.iter_mut().chain(later);
        let free = places.find(|place| place.is_none());
        free.map(|place| *place = Some(new)).is_some()
    }

    /// Takes the first.
    pub fn pop(&mut self) -> Option<T> {
        let first = self.places.get_mut(self.first)?.take()?;
        self.first = self.first.wrapping_add(1).checked_rem(N)?;
        Some(first)
    }

    /// Whether there is none.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.places.iter().all(Option::is_none)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn things_leave_as_they_came() {
        let mut line = Line::<u32, 3>::default();
        assert_eq!((line.pop(), line.is_empty()), (None, true));
        for start in 0..7 {
            for i in 0..3 {
                assert!(line.push(start + i));
            }
            assert!(!line.push(99) && !line.is_empty());
            assert_eq!(line.pop(), Some(start));
            assert!(line.push(50));
            assert_eq!([line.pop(), line.pop()], [Some(start + 1), Some(start + 2)]);
            assert_eq!((line.pop(), line.pop()), (Some(50), None));
        }
    }
}
