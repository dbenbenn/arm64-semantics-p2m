// Trampoline copied at run time to a fixed two-page area far from any test PC (TRAMP in
// runner.c): page 0 code, page 1 context. The test word itself lives on its own code page
// (see runner.c): entry loads the whole test state and jumps there with `br x9` to a
// one- or two-instruction pad just before the test word, which loads x9 (and may arm the
// exclusive monitor). Whatever the test word does, the next fetch traps (the code page is
// filled with UDF #0, other memory is not executable), and the signal handler resumes at
// `save` with every register as the instruction left it.
// Context layout: see runner.c (CTX_* offsets).
        .text
        .balign 4096
        .global tramp_start
tramp_start:
entry:
        adr     x9, ctx
        mov     x10, sp
        str     x10, [x9, #0x320]
        mrs     x10, tpidr_el0
        str     x10, [x9, #0x328]
        add     x11, x9, #0x320
        stp     x19, x20, [x11, #0x10]
        stp     x21, x22, [x11, #0x20]
        stp     x23, x24, [x11, #0x30]
        stp     x25, x26, [x11, #0x40]
        stp     x27, x28, [x11, #0x50]
        stp     x29, x30, [x11, #0x60]
        stp     d8, d9, [x11, #0x70]
        stp     d10, d11, [x11, #0x80]
        stp     d12, d13, [x11, #0x90]
        stp     d14, d15, [x11, #0xa0]
        mrs     x10, fpcr
        str     x10, [x9, #0x3d0]
        ldr     x10, [x9, #0x3e8]
        msr     tpidr_el0, x10
        ldr     x10, [x9, #0x110]
        msr     fpcr, x10
        ldr     x10, [x9, #0x108]
        msr     fpsr, x10
        ldr     x10, [x9, #0x100]
        msr     nzcv, x10
        add     x10, x9, #0x120
        ld1     {v0.2d, v1.2d, v2.2d, v3.2d}, [x10], #64
        ld1     {v4.2d, v5.2d, v6.2d, v7.2d}, [x10], #64
        ld1     {v8.2d, v9.2d, v10.2d, v11.2d}, [x10], #64
        ld1     {v12.2d, v13.2d, v14.2d, v15.2d}, [x10], #64
        ld1     {v16.2d, v17.2d, v18.2d, v19.2d}, [x10], #64
        ld1     {v20.2d, v21.2d, v22.2d, v23.2d}, [x10], #64
        ld1     {v24.2d, v25.2d, v26.2d, v27.2d}, [x10], #64
        ld1     {v28.2d, v29.2d, v30.2d, v31.2d}, [x10], #64
        ldr     x10, [x9, #0xf8]
        mov     sp, x10
        ldp     x0, x1, [x9, #0x00]
        ldp     x2, x3, [x9, #0x10]
        ldp     x4, x5, [x9, #0x20]
        ldp     x6, x7, [x9, #0x30]
        ldr     x8, [x9, #0x40]
        ldp     x10, x11, [x9, #0x50]
        ldp     x12, x13, [x9, #0x60]
        ldp     x14, x15, [x9, #0x70]
        ldp     x16, x17, [x9, #0x80]
        ldp     x18, x19, [x9, #0x90]
        ldp     x20, x21, [x9, #0xa0]
        ldp     x22, x23, [x9, #0xb0]
        ldp     x24, x25, [x9, #0xc0]
        ldp     x26, x27, [x9, #0xd0]
        ldp     x28, x29, [x9, #0xe0]
        ldr     x30, [x9, #0xf0]
        ldr     x9, [x9, #0x3e0]        // the pad's address; the pad loads the test's x9
        br      x9

        .global tramp_save
tramp_save:
        msr     tpidr_el0, x0
        adr     x0, ctx
        str     x1, [x0, #0x08]
        stp     x2, x3, [x0, #0x10]
        stp     x4, x5, [x0, #0x20]
        stp     x6, x7, [x0, #0x30]
        stp     x8, x9, [x0, #0x40]
        stp     x10, x11, [x0, #0x50]
        stp     x12, x13, [x0, #0x60]
        stp     x14, x15, [x0, #0x70]
        stp     x16, x17, [x0, #0x80]
        stp     x18, x19, [x0, #0x90]
        stp     x20, x21, [x0, #0xa0]
        stp     x22, x23, [x0, #0xb0]
        stp     x24, x25, [x0, #0xc0]
        stp     x26, x27, [x0, #0xd0]
        stp     x28, x29, [x0, #0xe0]
        str     x30, [x0, #0xf0]
        mrs     x1, tpidr_el0
        str     x1, [x0, #0x00]
        mov     x1, sp
        str     x1, [x0, #0xf8]
        mrs     x1, nzcv
        str     x1, [x0, #0x100]
        mrs     x1, fpsr
        str     x1, [x0, #0x108]
        mrs     x1, fpcr
        str     x1, [x0, #0x110]
        add     x1, x0, #0x120
        st1     {v0.2d, v1.2d, v2.2d, v3.2d}, [x1], #64
        st1     {v4.2d, v5.2d, v6.2d, v7.2d}, [x1], #64
        st1     {v8.2d, v9.2d, v10.2d, v11.2d}, [x1], #64
        st1     {v12.2d, v13.2d, v14.2d, v15.2d}, [x1], #64
        st1     {v16.2d, v17.2d, v18.2d, v19.2d}, [x1], #64
        st1     {v20.2d, v21.2d, v22.2d, v23.2d}, [x1], #64
        st1     {v24.2d, v25.2d, v26.2d, v27.2d}, [x1], #64
        st1     {v28.2d, v29.2d, v30.2d, v31.2d}, [x1], #64
        mov     x1, #0
        b       restore

        .global tramp_recover
tramp_recover:
        adr     x0, ctx
        mov     x1, #1
restore:
        ldr     x2, [x0, #0x328]
        msr     tpidr_el0, x2
        ldr     x2, [x0, #0x3d0]
        msr     fpcr, x2
        add     x3, x0, #0x320
        ldp     x19, x20, [x3, #0x10]
        ldp     x21, x22, [x3, #0x20]
        ldp     x23, x24, [x3, #0x30]
        ldp     x25, x26, [x3, #0x40]
        ldp     x27, x28, [x3, #0x50]
        ldp     x29, x30, [x3, #0x60]
        ldp     d8, d9, [x3, #0x70]
        ldp     d10, d11, [x3, #0x80]
        ldp     d12, d13, [x3, #0x90]
        ldp     d14, d15, [x3, #0xa0]
        ldr     x2, [x0, #0x320]
        mov     sp, x2
        mov     x0, x1
        ret

        .balign 4096
ctx:
        .space  4096
        .global tramp_end
tramp_end:
