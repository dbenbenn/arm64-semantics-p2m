// SIGILL probe: reads LE words on stdin, runs each once, writes hwcap,hwcap2 then one byte per word:
// '0' ran to the following brk, 'I' SIGILL, 'S' SIGSEGV, 'B' SIGBUS, 'F' SIGFPE, '?' other.
  .text
  .globl _start
_start:
  mov x9, sp
  ldr x10, [x9]
  add x9, x9, #8
  add x9, x9, x10, lsl #3
  add x9, x9, #8
1: ldr x10, [x9], #8
  cbnz x10, 1b
  adr x12, bss
  add x13, x12, #0x80, lsl #12      // results header
2: ldp x10, x11, [x9], #16
  cbz x10, 3f
  cmp x10, #16
  b.ne 4f
  str x11, [x13]
4: cmp x10, #26
  b.ne 2b
  str x11, [x13, #8]
  b 2b
3:
  // read stdin into input buffer
  add x14, x12, #0x200, lsl #12
  mov x15, #0
5: mov x0, #0
  add x1, x14, x15
  mov x2, #0x10000
  mov x8, #63
  svc #0
  cmp x0, #0
  b.le 6f
  add x15, x15, x0
  b 5b
6: lsr x15, x15, #2
  // state: [0]=i [8]=n [16]=input [24]=results+16 [32]=scratch mid [40]=saved sp
  str xzr, [x12]
  str x15, [x12, #8]
  str x14, [x12, #16]
  add x10, x13, #16
  str x10, [x12, #24]
  add x10, x12, #0x60, lsl #12
  str x10, [x12, #32]
  mov x10, sp
  str x10, [x12, #40]
  // sigaltstack: stack_t {ss_sp, ss_flags(int)+pad, ss_size}
  add x10, x12, #0x1, lsl #12
  str x10, [x12, #64]
  str xzr, [x12, #72]
  mov x10, #0x10000
  str x10, [x12, #80]
  add x0, x12, #64
  mov x1, #0
  mov x8, #132
  svc #0
  // sigaction {handler, flags, restorer, mask}
  adr x10, handler
  str x10, [x12, #96]
  mov x10, #0x0004
  movk x10, #0x0c00, lsl #16     // SA_SIGINFO|SA_ONSTACK|SA_RESTORER
  str x10, [x12, #104]
  adr x10, restorer
  str x10, [x12, #112]
  str xzr, [x12, #120]
  mov x19, #4
7: mov x0, x19
  add x1, x12, #96
  mov x2, #0
  mov x3, #8
  mov x8, #134
  svc #0
  add x19, x19, #1
  cmp x19, #12
  b.lo 7b
  ldr x19, [x12, #8]
  cbz x19, done
  b next
cont:
  msr fpcr, xzr
  adr x9, bss
  ldr x19, [x9]
  add x19, x19, #1
  str x19, [x9]
  ldr x20, [x9, #8]
  cmp x19, x20
  b.hs done
next:
  adr x9, bss
  ldr x19, [x9]
  ldr x21, [x9, #16]
  ldr w10, [x21, x19, lsl #2]
  adr x11, slot
  str w10, [x11]
  dc cvau, x11
  dsb ish
  ic ivau, x11
  dsb ish
  isb
  ldr x0, [x9, #32]
  mov x1, x0
  mov x2, x0
  mov x3, x0
  mov x4, x0
  mov x5, x0
  mov x6, x0
  mov x7, x0
  mov x8, x0
  mov x9, x0
  mov x10, x0
  mov x11, x0
  mov x12, x0
  mov x13, x0
  mov x14, x0
  mov x15, x0
  mov x16, x0
  mov x17, x0
  mov x18, x0
  mov x19, x0
  mov x20, x0
  mov x21, x0
  mov x22, x0
  mov x23, x0
  mov x24, x0
  mov x25, x0
  mov x26, x0
  mov x27, x0
  mov x28, x0
  mov x29, x0
  mov x30, x0
  b slot
  .p2align 6
slot:
  .word 0
  brk #0
  brk #0
  brk #0
  brk #0
  brk #0
  brk #0
  brk #0
done:
  adr x9, bss
  ldr x2, [x9, #8]
  add x2, x2, #16
  add x1, x9, #0x80, lsl #12
  mov x0, #1
  mov x8, #64
  svc #0
  mov x0, #0
  mov x8, #93
  svc #0
handler:
  adr x9, bss
  ldr x19, [x9]
  ldr x22, [x9, #24]
  mov w10, #'?'
  mov w11, #'0'
  cmp w0, #5
  csel w10, w11, w10, eq
  mov w11, #'I'
  cmp w0, #4
  csel w10, w11, w10, eq
  mov w11, #'S'
  cmp w0, #11
  csel w10, w11, w10, eq
  mov w11, #'B'
  cmp w0, #7
  csel w10, w11, w10, eq
  mov w11, #'F'
  cmp w0, #8
  csel w10, w11, w10, eq
  strb w10, [x22, x19]
  adr x11, cont
  str x11, [x2, #440]
  ldr x11, [x9, #40]
  str x11, [x2, #432]
  ret
restorer:
  mov x8, #139
  svc #0
  .p2align 12
bss:
