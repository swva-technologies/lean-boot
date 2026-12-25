/* SPDX-License-Identifier: MIT */
/* The test program, in the RAM of QEMU's `virt` board. The firmware is not linked at a
   fixed address; this program never leaves the emulator. */
ENTRY(entry)
SECTIONS
{
  . = 0x40200000;
  .text : { KEEP(*(.text.entry)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.*) }
  .bss (NOLOAD) : { *(.bss .bss.*) }
  .stack (NOLOAD) : ALIGN(16) { . += 0x200000; stack_top = .; }
  /DISCARD/ : { *(.eh_frame*) *(.comment) }
}
