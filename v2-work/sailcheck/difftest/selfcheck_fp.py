#!/usr/bin/env python3
"""Self-check (c): known FP results, hand-derived from the architecture (no other emulator).

Each row: word, inputs (V1, V2 low lanes), expected V0 low lane, expected FPSR bits.
Run: python3 selfcheck_fp.py
"""
import difftest as d

IOC, DZC, OFC, UFC, IXC, IDC = 1, 2, 4, 8, 16, 128
F32 = 0xffffffff
# word, v1, v2, lane mask, expected v0 lane, expected fpsr, what
ROWS = [
    (0x5ea1d820, 0x3f800000, 0, F32, 0x3f7f8000, 0, 'frecpe s0,s1: 1.0 -> 0.998046875 (table 511/512)'),
    (0x7ea1d820, 0x40800000, 0, F32, 0x3eff8000, 0, 'frsqrte s0,s1: 4.0 -> 0.4990234375'),
    (0x5ea1d820, 0x00000000, 0, F32, 0x7f800000, DZC, 'frecpe s0,s1: +0 -> +inf, DZC'),
    (0x7ea2d420, 0x3f800000, 0x40400000, F32, 0x40000000, 0, 'fabd s0,s1,s2: |1-3| = 2'),
    (0x4e22d420, 0x3f800000, 0x33800000, F32, 0x3f800000, IXC, 'fadd v0.4s: 1 + 2^-24 -> 1 (ties-to-even), IXC'),
    (0x7e616820, 0x3ff0000000000001, 0, F32, 0x3f800001, IXC, 'fcvtxn s0,d1: 1+2^-52 -> round to odd 0x3f800001, IXC'),
    (0x5e22dc20, 0x00000000, 0x7f800000, F32, 0x40000000, 0, 'fmulx s0,s1,s2: 0 * inf = 2.0, no IOC'),
    (0x5ea1f820, 0x3fc00000, 0, F32, 0x40000000, 0, 'frecpx s0,s1: 1.5 -> 2.0 (exponent inverted)'),
    (0x5e22fc20, 0x40000000, 0x3f800000, F32, 0x00000000, 0, 'frecps s0,s1,s2: 2 - 2*1 = 0'),
    (0x5ea2fc20, 0x40000000, 0x3f800000, F32, 0x00000000, 0, 'frsqrts s0,s1,s2: (3 - 2*1)/2 = 0.5 -> 0x3f000000'),
]
# frsqrts expected is 0.5
ROWS[-1] = ROWS[-1][:4] + (0x3f000000,) + ROWS[-1][5:]

sail = d.SailBackend()
cases = []
for i, (w, a, b, m, e, f, what) in enumerate(ROWS):
    c = d.Case(i, w)
    c.v[1], c.v[2] = a, b
    c.sp = d.MEMBASE + 0x1000
    cases.append(c)
res = sail.run(cases)
bad = 0
for (w, a, b, m, e, f, what), r in zip(ROWS, res):
    if not r.ok:
        print('FAIL %08x %s: status %s' % (w, what, r.status)); bad += 1; continue
    got, fp = r.v[0] & m, r.fpsr & 0x9f
    ok = got == e and fp == f
    bad += not ok
    print('%s %08x %-62s v0=%08x fpsr=%02x (want %08x %02x)' % ('ok  ' if ok else 'FAIL', w, what, got, fp, e, f))
sail.pipe.close()
print('%d/%d as expected' % (len(ROWS) - bad, len(ROWS)))
