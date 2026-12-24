/* SPDX-License-Identifier: MIT */
/* Links a core with nothing else. A symbol the core does not define fails this link, so
   one that refers to Lean's runtime does not build. Writable data is refused too: Lean
   fills a constant from a module initialiser, which never runs here. */
SECTIONS
{
  .text : { *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .data : { *(.data .data.* .bss .bss.* COMMON) }
  ASSERT(SIZEOF(.data) == 0, "the core has writable data, which only Lean's module initialiser would fill")
}
