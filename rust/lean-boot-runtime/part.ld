/* SPDX-License-Identifier: MIT */
/* The part of the firmware that stays for the operating system: code and constants in the first
   64 KiB, and its data from there on. It works at any address, and at another one later, so it
   may hold no address. The checks at the end see to that. */
ENTRY(part_start)
SECTIONS
{
  . = 0;
  .text : { KEEP(*(.text.head)) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  part_end = .;
  .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }
  .rela.dyn : { *(.rela .rela.*) }
  .got : { *(.got .got.plt) }
  .data : { *(.data .data.*) *(.bss .bss.*) *(COMMON) }
  .kept 0x10000 (NOLOAD) : { kept = .; . += 0x20000; }
  /* Not in the file. */
  .symtab : { *(.symtab) }
  .shstrtab : { *(.shstrtab) }
  .strtab : { *(.strtab) }
  /DISCARD/ : { *(.eh_frame*) *(.note*) *(.llvmbc) *(.llvmcmd) *(.comment) *(.debug_*)
    *(.ARM.attributes)
    *(.dynamic) *(.dynsym) *(.dynstr) *(.hash) *(.gnu.hash) }
}
ASSERT(part_end <= 0x10000, "the runtime part has too much code")
ASSERT(SIZEOF(.rela.dyn) == 0, "the runtime part holds an address")
ASSERT(SIZEOF(.data.rel.ro) == 0, "the runtime part holds an address")
ASSERT(SIZEOF(.got) == 0, "the runtime part holds a table of addresses")
ASSERT(SIZEOF(.data) == 0, "the runtime part has data that nobody sets up")
