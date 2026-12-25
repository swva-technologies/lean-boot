// SPDX-License-Identifier: MIT
//! The first and only program of the Linux system that the tests boot. It says that it runs,
//! reads one of UEFI's variables, tries to write it, and has the machine restarted, which Linux
//! does by `ResetSystem`.

#![cfg_attr(target_os = "none", no_std, no_main)]
#![allow(unsafe_code)]

/// The program runs only under Linux on AArch64. On the host there is nothing to do.
#[cfg(not(target_os = "none"))]
fn main() {}

#[cfg(target_os = "none")]
mod init {
    use core::arch::asm;
    use core::ffi::CStr;
    use core::panic::PanicInfo;

    /// Linux's numbers of its calls.
    mod number {
        pub(super) const MAKE_DIRECTORY: u64 = 34;
        pub(super) const MOUNT: u64 = 40;
        pub(super) const OPEN: u64 = 56;
        pub(super) const READ: u64 = 63;
        pub(super) const WRITE: u64 = 64;
        pub(super) const RESTART: u64 = 142;
    }

    /// Where the variables are to be seen, and the one that the test has made.
    const PLACE: &CStr = c"/variables";
    const VARIABLE: &CStr = c"/variables/LeanBootTest-00000001-0002-0003-0404-040404040404";

    /// Calls Linux.
    fn call(number: u64, arguments: [u64; 5]) -> i64 {
        let [mut a, b, c, d, e] = arguments;
        // SAFETY: the calls below give Linux addresses of constants and of a buffer that nobody
        // else uses, with their sizes.
        unsafe {
            asm!("svc #0", in("x8") number, inout("x0") a, in("x1") b, in("x2") c, in("x3") d,
                 in("x4") e, options(nostack));
        }
        a.cast_signed()
    }

    fn address<T>(at: *const T) -> u64 {
        at.expose_provenance() as u64
    }

    fn say(text: &[u8]) {
        call(
            number::WRITE,
            [1, address(text.as_ptr()), text.len() as u64, 0, 0],
        );
    }

    /// Says what a call gave, which is a number of bytes or an error.
    fn say_result(what: &[u8], result: i64) {
        say(what);
        let mut digits = [b'0'; 5];
        let mut rest = result.unsigned_abs();
        for digit in digits.iter_mut().rev() {
            *digit = rest.to_le_bytes()[0] % 10;
            rest /= 10;
            *digit |= b'0';
        }
        say(if result < 0 { b": error " } else { b": " });
        say(&digits);
        say(b"\n");
    }

    fn open(path: &CStr, how: u64) -> i64 {
        // A relative path would begin at the working directory.
        let here = (-100_i64).cast_unsigned();
        call(number::OPEN, [here, address(path.as_ptr()), how, 0o644, 0])
    }

    #[unsafe(no_mangle)]
    extern "C" fn _start() -> ! {
        say(b"\nuser space runs\n");
        let here = (-100_i64).cast_unsigned();
        let place = address(PLACE.as_ptr());
        call(number::MAKE_DIRECTORY, [here, place, 0o755, 0, 0]);
        let kind = address(c"efivarfs".as_ptr());
        say_result(
            b"mounting the variables",
            call(number::MOUNT, [kind, place, kind, 0, 0]),
        );
        let file = open(VARIABLE, 0);
        let mut data = [0_u8; 64];
        let buffer = address(data.as_mut_ptr());
        let read = call(number::READ, [file.cast_unsigned(), buffer, 64, 0, 0]);
        say_result(b"reading the variable", read);
        let size = usize::try_from(read).unwrap_or(0);
        // The first four bytes are the attributes.
        say(core::hint::black_box(&data)
            .get(4..size)
            .unwrap_or_default());
        // For writing.
        say_result(b"\nopening it for writing", open(VARIABLE, 1));
        // The two numbers without which Linux does nothing, and `LINUX_REBOOT_CMD_RESTART`.
        let restart = [0xfee1_dead, 0x2812_1969, 0x0123_4567, 0, 0];
        say_result(b"restarting", call(number::RESTART, restart));
        loop {
            core::hint::spin_loop();
        }
    }

    #[panic_handler]
    fn panic(_: &PanicInfo<'_>) -> ! {
        say(b"the program has failed\n");
        loop {
            core::hint::spin_loop();
        }
    }
}
