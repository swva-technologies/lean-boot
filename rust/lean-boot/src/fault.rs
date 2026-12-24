// SPDX-License-Identifier: MIT
//! What the processor says about a fault, in words.

use core::fmt;

/// The state at a fault, as the exception vectors store it.
#[repr(C)]
#[derive(Clone, Debug)]
pub struct Frame {
    /// `x0` to `x30`.
    pub x: [u64; 31],
    /// The stack pointer.
    pub sp: u64,
    /// `ELR_EL1`: where it happened.
    pub elr: u64,
    /// `SPSR_EL1`: the processor's state there.
    pub spsr: u64,
    /// `ESR_EL1`: what happened.
    pub esr: u64,
    /// `FAR_EL1`: the address that was used, for some causes.
    pub far: u64,
    /// Which of the 16 vectors was taken.
    pub vector: u64,
    /// The address the firmware runs at.
    pub image: u64,
}

impl Frame {
    /// The kind of exception, by its vector.
    const fn kind(&self) -> &'static str {
        match self.vector & 3 {
            0 => "exception",
            1 => "unexpected IRQ",
            2 => "unexpected FIQ",
            _ => "SError",
        }
    }

    /// The cause (Arm ARM, D24.2.41), for an exception that has one.
    const fn cause(&self) -> &'static str {
        if self.vector & 3 != 0 {
            return "";
        }
        // The status codes of an abort: its low six bits.
        let missing = self.esr & 0x3c == 0x04;
        let refused = self.esr & 0x3c == 0x0c;
        match self.esr >> 26 {
            0x20 | 0x21 if missing => ": jump to an address that is not mapped",
            0x20 | 0x21 if refused => ": jump to memory that is not code",
            0x20 | 0x21 => ": failed instruction fetch",
            0x24 | 0x25 if self.esr & 0x3f == 0x21 => ": access that is not aligned",
            0x24 | 0x25 if missing => ": access to an address that is not mapped",
            0x24 | 0x25 if refused => ": write to memory that is read-only",
            0x24 | 0x25 => ": failed load or store",
            0x22 => ": jump to an address that is not aligned",
            0x26 => ": stack pointer that is not aligned",
            0x07 => ": use of floating point",
            0x15 => ": supervisor call",
            0x3c => ": breakpoint instruction",
            0x00 => ": undefined instruction",
            _ => ": see ESR",
        }
    }
}

impl fmt::Display for Frame {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "fault: {}{}", self.kind(), self.cause())?;
        let inside = self.elr.wrapping_sub(self.image);
        writeln!(
            f,
            "  at {:#x}, which is the firmware's start + {inside:#x}",
            self.elr
        )?;
        writeln!(
            f,
            "  ESR {:#x}  FAR {:#x}  SPSR {:#x}",
            self.esr, self.far, self.spsr
        )?;
        let numbered = self.x.iter().zip(0..);
        for (value, i) in numbered {
            write!(f, "  x{i:<2} {value:016x}")?;
            if i % 4 == 3 {
                writeln!(f)?;
            }
        }
        writeln!(f, "  sp  {:016x}", self.sp)
    }
}

#[cfg(test)]
mod tests {
    extern crate std;
    use super::*;
    use std::string::ToString;

    #[test]
    fn names_the_cause() {
        let mut frame = Frame {
            x: [0; 31],
            sp: 0,
            elr: 0x4020_1000,
            spsr: 0,
            esr: 0x9600_004f,
            far: 0,
            vector: 4,
            image: 0x4020_0000,
        };
        for (vector, esr, expected) in [
            (4, 0x9600_004f, "write to memory that is read-only"),
            (4, 0x9600_0007, "access to an address that is not mapped"),
            (4, 0x8600_000f, "jump to memory that is not code"),
            (4, 0xf200_0001, "breakpoint"),
            (5, 0x9600_004f, "unexpected IRQ\n"),
        ] {
            (frame.vector, frame.esr) = (vector, esr);
            let text = frame.to_string();
            assert!(text.contains(expected), "{text}");
            assert!(text.contains("start + 0x1000"), "{text}");
        }
    }
}
