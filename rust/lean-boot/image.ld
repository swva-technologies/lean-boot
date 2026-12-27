/* SPDX-License-Identifier: MIT */
/* The firmware, linked at 0 and moved by itself to where it is loaded. Code, constants
   and data are in pages of their own, so that each can have its own permissions. */
ENTRY(head)
SECTIONS
{
  . = 0;
  image_start = .;
  .text : { KEEP(*(.text.head)) *(.text .text.*) . = ALIGN(4096); }
  constants_start = .;
  .rodata : { *(.rodata .rodata.*) }
  .data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }
  .rela.dyn : { relocations_start = .; *(.rela .rela.*) relocations_end = .; }
  .got : { *(.got .got.plt) }
  /* One page for the programs that may start. `scripts/secure_boot.py` fills it in. */
  .allowed : ALIGN(4096) { allowed_start = .; KEEP(*(.allowed)) }
  . = ALIGN(4096);
  data_start = .;
  .data : { *(.data .data.*) . = ALIGN(16); }
  /* From here on nothing is in the file. */
  .bss (NOLOAD) : { zero_start = .; *(.bss .bss.*) *(COMMON) . = ALIGN(16); zero_end = .; }
  /* A stack that grows too far meets a page that is not mapped. */
  .stack (NOLOAD) : ALIGN(4096)
  {
    fault_stack_start = .;
    . += 0x2000;
    fault_stack_end = .;
    guard_start = .;
    . += 0x1000;
    guard_end = .;
    . += 0x40000;
    stack_end = .;
  }
  image_end = .;
  image_size = ABSOLUTE(image_end - image_start);

  /* Not loaded. */
  .symtab : { *(.symtab) }
  .shstrtab : { *(.shstrtab) }
  .strtab : { *(.strtab) }
  .comment : { *(.comment) }
  .debug_abbrev : { *(.debug_abbrev) }
  .debug_aranges : { *(.debug_aranges) }
  .debug_info : { *(.debug_info) }
  .debug_line : { *(.debug_line) }
  .debug_line_str : { *(.debug_line_str) }
  .debug_ranges : { *(.debug_ranges) }
  .debug_rnglists : { *(.debug_rnglists) }
  .debug_loc : { *(.debug_loc) }
  .debug_loclists : { *(.debug_loclists) }
  .debug_frame : { *(.debug_frame) }
  .debug_str : { *(.debug_str) }
  .debug_str_offsets : { *(.debug_str_offsets) }
  .debug_addr : { *(.debug_addr) }
  .debug_pubnames : { *(.debug_pubnames) }
  .debug_pubtypes : { *(.debug_pubtypes) }
  .debug_macinfo : { *(.debug_macinfo) }
  .ARM.attributes : { *(.ARM.attributes) }
  /DISCARD/ : { *(.eh_frame*) *(.note*) *(.llvmbc) *(.llvmcmd)
    *(.dynamic) *(.dynsym) *(.dynstr) *(.hash) *(.gnu.hash) }
}
