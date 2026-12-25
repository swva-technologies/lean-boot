// SPDX-License-Identifier: MIT
//! Calls from the firmware into programs, and the ways back.
//!
//! Before each call, the caller has seen that there is code at the address, and has borrowed
//! nothing of the firmware's state.

#![allow(unsafe_code)]

use core::arch::global_asm;
use core::mem::transmute;
use core::ptr;
use core::sync::atomic::{AtomicU64, Ordering};

use lean_boot::events::Notification;
use lean_boot_uefi::devices::{KeyData, KeyNotify};
use lean_boot_uefi::files::LoadFile;
use lean_boot_uefi::hii::{List, PackageNotify};
use lean_boot_uefi::protocols::{Offer, Stop, Unload};
use lean_boot_uefi::tables::Notify;
use lean_boot_uefi::{Address, Handle, Status};

use crate::images::IMAGES;
use crate::protocols::{install_list, uninstall_list};

// `enter_program` keeps what a function must keep and calls the program. `leave_program`
// goes back to where `enter_program` was called from, whatever the program has called since.
global_asm!(
    ".section .text.calls, \"ax\"",
    ".arch_extension fp",
    ".arch_extension simd",
    // x0 is the entry, x1 and x2 are its arguments, and x3 is where to keep the stack pointer.
    ".global enter_program",
    "enter_program:",
    "stp x29, x30, [sp, #-176]!",
    "stp x19, x20, [sp, #16]",
    "stp x21, x22, [sp, #32]",
    "stp x23, x24, [sp, #48]",
    "stp x25, x26, [sp, #64]",
    "stp x27, x28, [sp, #80]",
    "stp d8, d9, [sp, #96]",
    "stp d10, d11, [sp, #112]",
    "stp d12, d13, [sp, #128]",
    "stp d14, d15, [sp, #144]",
    "mrs x9, fpcr",
    "str x9, [sp, #160]",
    "mov x29, sp",
    "str x29, [x3]",
    "mov x9, x0",
    "mov x0, x1",
    "mov x1, x2",
    "blr x9",
    "b 1f",
    // x0 is the status, and x1 the stack pointer that was kept.
    ".global leave_program",
    "leave_program:",
    "mov sp, x1",
    "1:",
    "ldr x9, [sp, #160]",
    "msr fpcr, x9",
    "ldp x19, x20, [sp, #16]",
    "ldp x21, x22, [sp, #32]",
    "ldp x23, x24, [sp, #48]",
    "ldp x25, x26, [sp, #64]",
    "ldp x27, x28, [sp, #80]",
    "ldp d8, d9, [sp, #96]",
    "ldp d10, d11, [sp, #112]",
    "ldp d12, d13, [sp, #128]",
    "ldp d14, d15, [sp, #144]",
    "ldp x29, x30, [sp], #176",
    "ret",
    // Functions of any number of arguments. The registers go right below the arguments that
    // are on the stack, so that all but the first are one list.
    ".macro listed name, target",
    ".global \\name",
    "\\name:",
    "sub sp, sp, #80",
    "stp x29, x30, [sp]",
    "stp x0, x1, [sp, #16]",
    "stp x2, x3, [sp, #32]",
    "stp x4, x5, [sp, #48]",
    "stp x6, x7, [sp, #64]",
    "mov x29, sp",
    "add x1, sp, #24",
    "bl \\target",
    "ldp x29, x30, [sp], #80",
    "ret",
    ".endm",
    "listed install_multiple, {install}",
    "listed uninstall_multiple, {uninstall}",
    install = sym install_list,
    uninstall = sym uninstall_list,
);

/// Arguments of a function that takes any number of them, all of 64 bits.
type Listed =
    unsafe extern "efiapi" fn(u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64) -> Status;

// SAFETY: these are the functions above.
unsafe extern "C" {
    fn enter_program(
        entry: u64,
        handle: Handle,
        system: Address,
        stack: *const AtomicU64,
    ) -> Status;
    fn leave_program(status: Status, stack: u64) -> !;
    safe fn install_multiple();
    safe fn uninstall_multiple();
}

/// `InstallMultipleProtocolInterfaces` and `UninstallMultipleProtocolInterfaces`.
pub(crate) fn listed() -> [Listed; 2] {
    // SAFETY: both take their arguments as the type says, and keep what a function must keep.
    // They read only as many as there are before a zero.
    [install_multiple, uninstall_multiple]
        .map(|f| unsafe { transmute::<unsafe extern "C" fn(), Listed>(f) })
}

/// Where each running program was started from: the stack pointer of `enter_program`.
static STACKS: [AtomicU64; IMAGES] = [const { AtomicU64::new(0) }; IMAGES];

/// Runs the program in place `image` until it returns or [`leave`] is called for it.
pub(crate) fn enter(image: usize, entry: u64, handle: Handle, system: Address) -> Status {
    let Some(stack) = STACKS.get(image) else {
        return Status::LOAD_ERROR;
    };
    // SAFETY: the loader has put a program here, and its entry is code of its own. What it
    // does then is trusted: it runs at the firmware's level.
    unsafe { enter_program(entry, handle, system, stack) }
}

/// Goes back to where the program in this place was started, as if it had returned.
pub(crate) fn leave(image: usize, status: Status) -> ! {
    match STACKS.get(image).map(|stack| stack.load(Ordering::Relaxed)) {
        // SAFETY: the program is running, so `enter_program` has not returned, and all that is
        // below it on the stack is given up. No function there has borrowed anything.
        Some(stack) if stack != 0 => unsafe { leave_program(status, stack) },
        _ => crate::start::stop("no program to leave"),
    }
}

/// A function that a program has given, as a pointer to call.
macro_rules! function {
    ($address:expr, $type:ty) => {{
        let address = usize::try_from($address).unwrap_or(0);
        // SAFETY: there is code at the address, and the program says that it is a function of
        // this type. Nothing can check that.
        unsafe { transmute::<*const (), $type>(ptr::with_exposed_provenance(address)) }
    }};
}

/// Calls the function of an event.
pub(crate) fn notify(n: &Notification) {
    let function = function!(n.function, Notify);
    // SAFETY: the program gave the function and its context for this.
    unsafe { function(n.event, n.context) };
}

/// Calls `Supported` or `Start` of a driver.
pub(crate) fn offer(
    function: Address,
    driver: Address,
    controller: Handle,
    path: Address,
) -> Status {
    let function = function!(function, Offer);
    // SAFETY: the driver installed the function for this.
    unsafe { function(driver, controller, path) }
}

/// Calls `Stop` of a driver.
pub(crate) fn stop(
    function: Address,
    driver: Address,
    controller: Handle,
    children: &[Handle],
) -> Status {
    let function = function!(function, Stop);
    let list = if children.is_empty() {
        0
    } else {
        children.as_ptr().expose_provenance() as u64
    };
    // SAFETY: the driver installed the function for this, and only reads the list.
    unsafe { function(driver, controller, children.len() as u64, list) }
}

/// Calls `Unload` of a program.
pub(crate) fn unload(function: Address, image: Handle) -> Status {
    let function = function!(function, Unload);
    // SAFETY: the program gave the function for this.
    unsafe { function(image) }
}

/// Calls `LoadFile` of a program.
pub(crate) fn load_file(
    function: Address,
    interface: Address,
    path: Address,
    boot_policy: u8,
    size: &mut u64,
    data: Address,
) -> Status {
    let function = function!(function, LoadFile);
    let size = ptr::from_mut(size).expose_provenance() as u64;
    // SAFETY: the program installed the function for this. It writes the size, and as many bytes
    // to the memory as the size said.
    unsafe { function(interface, path, boot_policy, size, data) }
}

/// Calls a function that waits for a key.
pub(crate) fn tell_of_key(function: Address, key: &KeyData) {
    let function = function!(function, KeyNotify);
    // SAFETY: the program registered the function for this. What it answers does not matter.
    let _ = unsafe { function(ptr::from_ref(key).expose_provenance() as u64) };
}

/// Calls a function that hears of changes in the HII database.
pub(crate) fn tell_of_package(
    function: Address,
    kind: u8,
    guid: Address,
    package: Address,
    list: List,
    news: u64,
) {
    let function = function!(function, PackageNotify);
    // SAFETY: the program registered the function for this. What it answers does not matter.
    let _ = unsafe { function(kind, guid, package, list, news) };
}
