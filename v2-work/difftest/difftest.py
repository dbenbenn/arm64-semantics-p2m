#!/usr/bin/env python3
"""Differential tester for the Arm64 semantics (v1 and v2): one instruction, Lean against qemu-user,
Unicorn, Sail-ARM (Arm's ASL, under Isla) or a real CPU (adb or ssh).

See README.md in this directory. Quick use:

    python3 difftest.py run --ext empty --spec v1 -n 3000
    python3 difftest.py run --ext simdScalar --space simd -n 20000
    python3 difftest.py run --space base-branch -n 20000 --pac off      # v1 base ISA, branches
    python3 difftest.py run --space base -n 4000 --backends sail,qemu   # against Sail-ARM
    python3 difftest.py one --ext empty 4e284a20          # one word, random state, verbose
"""
import argparse
import json
import os
import random
import subprocess
import sys
import threading
import time
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
LEAN_EXE = os.path.join(REPO, '.lake', 'build', 'bin', 'diffstep')
RUNNER = os.path.join(HERE, 'qemu', 'runner')
SPECDIR = os.path.join(REPO, 'v2-work', 'sailcheck')      # the Sail-ARM oracle (tools/setup.sh there)
SAILSTEP = os.path.join(SPECDIR, 'runner', 'target', 'release', 'sailstep')
SAIL_IR = os.path.join(SPECDIR, 'dl', 'ir', 'armv9p4-v128.ir')   # tools/patch_ir.py
SAIL_CFG = os.path.join(SPECDIR, 'isla-cfg', 'armv9p4.toml')
SAIL_THREADS = int(os.environ.get('SAIL_THREADS', '20'))
QEMU = '/nix/store/72yvgbzqvh99gd35nclwckvbgr7fcb8j-qemu-user-10.2.4/bin/qemu-aarch64'
UNICORN_PATH = '/nix/store/v5m56nazq2zlh96bm7hcig6g9gnvwjqd-python3.13-unicorn-2.1.4/lib/python3.13/site-packages'
LLVM_MC = '/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin/llvm-mc'

PC = 0x300000800            # the default test PC (the runner places the word at the case's pc)
PC_BASE = 0x4b5c3d2800      # the default PC of base-ISA cases: no sum of edge values lands near it
TRAMP_FAR = 0x2c7a6c3000    # the runner's trampoline (qemu/runner.c TRAMP), two pages
MEMBASE = 0x7e0000000       # two pages; the window straddles the page boundary
WOFF = 0x1000 - 256
WLEN = 512
FPSR_MASK = 0x0800009f
M64 = (1 << 64) - 1


# ----------------------------------------------------------------------------- cases

class Case:
    __slots__ = ('id', 'word', 'pc', 'x', 'sp', 'nzcv', 'fpsr', 'v', 'perms', 'win', 'tpidr')

    def __init__(self, id, word):
        self.id = id
        self.word = word
        self.pc = PC
        self.x = [0] * 31
        self.sp = MEMBASE + 0x1000
        self.nzcv = 0
        self.fpsr = 0
        self.v = [0] * 32
        self.perms = 'ww'
        self.win = bytes(WLEN)
        self.tpidr = 0

    def line(self):
        f = [str(self.id), '%08x' % self.word, '%016x' % self.pc]
        f += ['%016x' % r for r in self.x]
        f += ['%016x' % self.sp, '%x' % self.nzcv, '%08x' % self.fpsr]
        f += ['%032x' % r for r in self.v]
        f += ['%x' % MEMBASE, self.perms, '%x' % WOFF, self.win.hex(), '%x' % self.tpidr]
        return ' '.join(f)

    def copy(self, id=None):
        c = Case(self.id if id is None else id, self.word)
        c.pc, c.x, c.sp, c.nzcv, c.fpsr = self.pc, list(self.x), self.sp, self.nzcv, self.fpsr
        c.v, c.perms, c.win, c.tpidr = list(self.v), self.perms, self.win, self.tpidr
        return c

    def describe(self):
        out = ['word %08x  pc %x  sp %x  nzcv %x  fpsr %08x  pages %s (base %x)%s' %
               (self.word, self.pc, self.sp, self.nzcv, self.fpsr, self.perms, MEMBASE,
                '  tpidr_el0 %x' % self.tpidr if self.tpidr else '')]
        for i, r in enumerate(self.x):
            if r:
                out.append('  x%d = %016x' % (i, r))
        for i, r in enumerate(self.v):
            if r:
                out.append('  v%d = %032x' % (i, r))
        if any(self.win):
            out.append('  mem[%x..%x) = %s' % (MEMBASE + WOFF, MEMBASE + WOFF + WLEN, self.win.hex()))
        return '\n'.join(out)


class Result:
    __slots__ = ('id', 'status', 'pc', 'x', 'sp', 'nzcv', 'fpsr', 'v', 'mem', 'raw', 'tpidr')

    @staticmethod
    def parse(line):
        f = line.split()
        r = Result()
        r.raw = line
        r.id = f[0]
        r.status = f[1]
        r.tpidr = None
        if len(f) < 70:
            r.pc = None
            return r
        r.pc = int(f[2], 16)
        r.x = [int(t, 16) for t in f[3:34]]
        r.sp = int(f[34], 16)
        r.nzcv = int(f[35], 16)
        r.fpsr = int(f[36], 16)
        r.v = [int(t, 16) for t in f[37:69]]
        r.mem = f[69] if len(f) > 69 else '-'
        r.tpidr = int(f[70], 16) if len(f) > 70 and not f[70].startswith('clamp=') else None
        return r

    @property
    def ok(self):
        return self.status == 'ok'


# ----------------------------------------------------------------------------- values

def fp_specials(bits):
    if bits == 16:
        e, m = 5, 10
    elif bits == 32:
        e, m = 8, 23
    else:
        e, m = 11, 52
    sign = 1 << (bits - 1)
    emax = ((1 << e) - 1) << m
    one = ((1 << (e - 1)) - 1) << m
    vals = [0, emax, emax | (1 << (m - 1)), emax | 1, emax | ((1 << m) - 1), 1, (1 << m) - 1,
            emax - 1, one, one | 1, 1 << m, one + (1 << m), (one - (1 << m)) | ((1 << m) - 1)]
    return vals + [v | sign for v in vals]


INT_EDGES = {}
for _b in (8, 16, 32, 64):
    _s = 1 << (_b - 1)
    INT_EDGES[_b] = [0, 1, 2, (1 << _b) - 1, (1 << _b) - 2, _s, _s - 1, _s + 1, _s >> 1]
FP_EDGES = {b: fp_specials(b) for b in (16, 32, 64)}


def rand_lane(rng, bits):
    r = rng.random()
    if r < 0.25:
        return rng.choice(INT_EDGES[bits])
    if r < 0.5 and bits in FP_EDGES:
        return rng.choice(FP_EDGES[bits])
    if r < 0.6 and bits in FP_EDGES:
        # small-magnitude float near 1.0 with random low mantissa bits
        v = rng.choice(FP_EDGES[bits][8:10])
        return v ^ rng.getrandbits(bits // 2)
    return rng.getrandbits(bits)


def rand_v(rng):
    r = rng.random()
    if r < 0.15:
        return rng.getrandbits(128)
    if r < 0.2:
        return rng.choice([0, (1 << 128) - 1])
    bits = rng.choice((8, 16, 32, 64, 16, 32, 64))
    v = 0
    for i in range(128 // bits):
        v |= rand_lane(rng, bits) << (i * bits)
    return v


def rand_ptr(rng):
    return MEMBASE + 0x1000 + rng.randrange(-256, 256)


def rand_x(rng):
    r = rng.random()
    if r < 0.35:
        return rand_ptr(rng)
    if r < 0.55:
        return rng.choice(INT_EDGES[64] + INT_EDGES[32] + [rng.randrange(0, 64), rng.randrange(-64, 64) & M64])
    return rng.getrandbits(64)


VMODE = 'mixed'


def rand_v_fp(rng, bits):
    v = 0
    for i in range(128 // bits):
        r = rng.random()
        if r < 0.5:
            lane = rng.choice(FP_EDGES[bits])
        elif r < 0.75:
            lane = rng.choice(FP_EDGES[bits][8:10]) ^ rng.getrandbits(bits // 2)
        elif r < 0.85:
            lane = rng.getrandbits(bits - 1 - (5 if bits == 16 else 8 if bits == 32 else 11)) | (rng.getrandbits(1) << (bits - 1))
        else:
            lane = rng.getrandbits(bits)
        v |= lane << (i * bits)
    return v


def rand_state(rng, case):
    case.x = [rand_x(rng) for _ in range(31)]
    case.sp = (MEMBASE + 0x1000 + rng.randrange(-256, 256)) & ~15
    case.nzcv = rng.getrandbits(4)
    case.fpsr = (rng.getrandbits(32) & FPSR_MASK) if rng.random() < 0.3 else 0
    if VMODE == 'fp' and rng.random() < 0.85:
        bits = rng.choice((16, 32, 64))
        case.v = [rand_v_fp(rng, bits) for _ in range(32)]
    else:
        case.v = [rand_v(rng) for _ in range(32)]
    case.perms = 'w' + rng.choice('wwrnu')
    case.win = bytes(rng.getrandbits(8) for _ in range(WLEN))
    # Loads and stores (op0 = x1x0): base register Rn points into the window (Rn = 31 is SP),
    # and a post-index register Rm is a small offset.
    w = case.word
    if (w >> 25) & 5 == 4:
        rn = (w >> 5) & 31
        if rn < 31:
            case.x[rn] = rand_ptr(rng)
        rm = (w >> 16) & 31
        if rm < 31 and rm != rn and rng.random() < 0.7:
            case.x[rm] = rng.randrange(-64, 65) & M64
    if BASE:
        base_extras(rng, case)
    return case


# ----------------------------------------------------------------------------- base ISA cases
#
# For the general-purpose (v1 base) spaces (`--space base*`), cases get more: edge values aimed at
# the integer instructions, aligned pointers for exclusives and atomics, a random TPIDR_EL0, and a
# PC chosen per instruction for the PC-dependent ones (branches, ADR/ADRP, literal loads), with
# branch targets that land in the code page, at a misaligned or tagged address, in the data
# window or elsewhere. None of this runs for the other spaces, so their seeds reproduce the
# earlier reports exactly.

BASE = False                 # set by cmd_run for --space base*
SP_MISALIGN = 0.0            # probability of a misaligned SP (SCTLR_EL1.SA0 checks; qemu-user does not)

X_EDGES = [0, 1, 2, 3, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x10000,
           0x7fffffff, 0x80000000, 0x80000001, 0xffffffff, 0x100000000, 0x1ffffffff,
           0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, M64, M64 - 1,
           0xffffffff00000000, 0x00000000ffff0000, 0x5555555555555555, 0xaaaaaaaaaaaaaaaa]


def code_region(pc):
    lo = (pc & ~0xfff) - 0x1000
    return lo, lo + 0x3000


def pc_ok(pc, npages=2):
    """Can the runner place a test word at pc (code region clear of the data pages and trampoline)?"""
    lo, hi = code_region(pc)
    return (pc & 3 == 0 and lo >= 0x10000000 and hi <= 0x7f00000000
            and not (lo < MEMBASE + npages * 0x1000 and MEMBASE < hi)
            and not (lo < TRAMP_FAR + 0x2000 and TRAMP_FAR < hi))


def rand_pc(rng):
    while True:
        page = rng.randrange(0x10000, 0x7d00000) << 12
        r = rng.random()
        off = rng.choice([0, 4, 8, 0xff8, 0xffc]) if r < 0.4 else rng.randrange(0, 0x1000, 4)
        if r > 0.85:   # near a 4 GiB or 1 MiB boundary
            page = (rng.randrange(1, 0x7c) << 32) - rng.choice([0, 0x1000, 0x100000])
        pc = page + off
        if pc_ok(pc):
            return pc


def is_b(w): return (w & 0x7c000000) == 0x14000000          # B, BL (imm26)
def is_bcond(w): return (w & 0xff000000) == 0x54000000      # B.cond, BC.cond (imm19)
def is_cbz(w): return (w & 0x7e000000) == 0x34000000        # CBZ, CBNZ (imm19)
def is_tbz(w): return (w & 0x7e000000) == 0x36000000        # TBZ, TBNZ (imm14)
def is_breg(w): return (w & 0xfe000000) == 0xd6000000       # BR, BLR, RET (and PAC forms)
def is_lit(w): return (w & 0x3b000000) == 0x18000000        # LDR/LDRSW/PRFM literal, LDR S/D/Q literal
def is_adr(w): return (w & 0x1f000000) == 0x10000000        # ADR, ADRP


def set_field(w, lo, n, v):
    m = ((1 << n) - 1) << lo
    return (w & ~m) | ((v << lo) & m)


def branch_field(w):
    """(lsb, width) of the word's PC-relative offset field (in words), or None."""
    if is_b(w):
        return 0, 26
    if is_bcond(w) or is_cbz(w) or is_lit(w):
        return 5, 19
    if is_tbz(w):
        return 5, 14
    return None


def rand_branch_offset(rng, n):
    """A word offset for an n-bit field: random, small (lands on the code page), 0 (a branch to
    itself, which loops: the runner's timer stops it) or 1 (the next word). Never -1 to -3: the
    runner's pad sits there."""
    while True:
        r = rng.random()
        if r < 0.45:
            off = rng.randrange(-(1 << (n - 1)), 1 << (n - 1))
        elif r < 0.85:
            off = rng.randrange(-300, 300)
        elif r < 0.88:
            off = 0
        else:
            off = 1
        if off not in (-1, -2, -3):
            return off


def rand_ptr_aligned(rng):
    a = rand_ptr(rng)
    r = rng.random()
    if r < 0.5:
        return a & ~15
    if r < 0.7:
        return a & ~7
    return a


def base_extras(rng, case):
    w = case.word
    case.pc = PC_BASE
    for i in range(31):
        if rng.random() < 0.15:
            case.x[i] = rng.choice(X_EDGES)
        elif rng.random() < 0.05:    # a tagged pointer into the window (TBI)
            case.x[i] = rand_ptr(rng) | (rng.randrange(1, 256) << 56)
    case.tpidr = rng.getrandbits(64) if rng.random() < 0.5 else 0
    if rng.random() < SP_MISALIGN:
        case.sp += rng.choice([1, 4, 8])
    if (w >> 25) & 5 == 4 and not is_lit(w):
        rn = (w >> 5) & 31
        if rn < 31 and rng.random() < 0.9:
            case.x[rn] = rand_ptr_aligned(rng)
    if is_lit(w):
        if rng.random() < 0.85:
            # land in the data window (or just across into the second page), from a PC at
            # least 16 KiB away so the code region never overlaps the data pages
            while True:
                t = (MEMBASE + WOFF + rng.randrange(-16, WLEN + 16)) & ~3
                off = rng.choice([-1, 1]) * rng.randrange(0x1000, 0x3ffff)
                pc = t - 4 * off
                if pc_ok(pc):
                    break
            case.pc = pc
            case.word = w = set_field(w, 5, 19, off)
        else:
            while True:
                off = rand_branch_offset(rng, 19)
                t = (case.pc + 4 * off) & M64
                lo, hi = code_region(case.pc)
                if not lo <= t < hi:
                    break
            case.word = w = set_field(w, 5, 19, off)
        return case
    if is_adr(w):
        if rng.random() < 0.6:
            case.pc = rand_pc(rng)
        return case
    f = branch_field(w)
    if f:
        if rng.random() < 0.4:
            case.pc = rand_pc(rng)
        if rng.random() < 0.8:
            case.word = w = set_field(w, f[0], f[1], rand_branch_offset(rng, f[1]))
        if is_cbz(w) and w & 31 != 31 and rng.random() < 0.4:
            case.x[w & 31] = rng.choice([0, 1 << 32, 1 << 63, 1])
        if is_tbz(w) and w & 31 != 31 and rng.random() < 0.3:
            case.x[w & 31] = rng.choice([0, M64])
        return case
    if is_breg(w):
        if rng.random() < 0.4:
            case.pc = rand_pc(rng)
        rn = (w >> 5) & 31
        if rn < 31:
            pc = case.pc
            r = rng.random()
            if r < 0.4:
                k = rng.choice([kk for kk in range(-200, 200) if kk not in (-1, -2, -3)])
                t = pc + 4 * k
            elif r < 0.45 and not (rn == 30 and (w >> 21) & 3 == 1):
                # a branch to itself (the runner's loop timer stops it); not for BLR X30, which is
                # not idempotent (the second execution branches to the new X30 = pc + 4)
                t = pc
            elif r < 0.55:
                t = pc + 4 * rng.randrange(1, 100) + rng.choice([1, 2, 3])     # misaligned
            elif r < 0.65:
                t = (pc + 4 * rng.randrange(1, 100)) | (rng.randrange(1, 256) << 56)   # tagged
            elif r < 0.75:
                t = rand_ptr(rng)                                          # data, not executable
            elif r < 0.8:
                t = 0
            else:
                t = rng.getrandbits(64) if rng.random() < 0.5 else rng.randrange(0x10000000, 1 << 39) & ~3
            case.x[rn] = t & M64
    return case


# ----------------------------------------------------------------------------- encodings

def parse_spec_line(s):
    """`mask/value` (hex) or a single word (hex)."""
    s = s.strip()
    if '/' in s:
        m, v = s.split('/')
        return int(m, 16), int(v, 16)
    return 0xffffffff, int(s, 16)


def alias(rng, w):
    """With probability 1/4, make Rn (bits 9:5) or Rm (bits 20:16) equal Rd (bits 4:0), to
    exercise destination/source aliasing. The decoder filter runs afterwards."""
    r = rng.random()
    rd = w & 31
    if r < 0.125:
        return (w & ~(31 << 5)) | (rd << 5)
    if r < 0.25:
        return (w & ~(31 << 16)) | (rd << 16)
    return w


def rand_word(rng, mask, value):
    return (value & mask) | (rng.getrandbits(32) & ~mask & 0xffffffff)


# Encoding sets for v1 validation: (name, mask, value). Free bits are random.
V1_SPECS = [
    # AdvSIMD shift by immediate (immh != 0), vector: 0 Q U 011110 immh immb opcode 1 Rn Rd
    ('simd-shift-imm', 0x9f800400, 0x0f000400),
    # AdvSIMD three same: 0 Q U 01110 size 1 Rm opcode 1 Rn Rd
    ('simd-three-same', 0x9f200400, 0x0e200400),
    # AdvSIMD two-reg misc: 0 Q U 01110 size 10000 opcode 10 Rn Rd
    ('simd-two-reg-misc', 0x9f3e0c00, 0x0e200800),
    # PMULL/PMULL2 (8-bit and 64-bit)
    ('pmull', 0xbf20fc00, 0x0e20e000),
    # AESE/AESD/AESMC/AESIMC
    ('aes', 0xffffcc00, 0x4e284800),
    # EOR3 / BCAX
    ('eor3-bcax', 0xffc08000, 0xce000000),
    # LD1/ST1 single structure (no offset and post-index)
    ('ld1st1-single', 0xbf9f0000, 0x0d000000),
    ('ld1st1-single-post', 0xbfa00000, 0x0d800000),
]

# The AdvSIMD + FP + crypto data-processing and load/store spaces, used to sample a group's
# encodings (the group's decoder filters them). (name, mask, value)
SPACES = {
    'simd': [
        ('advsimd-vector', 0x9f000000, 0x0e000000),   # 0 Q U 01110 ...
        ('advsimd-vector-f', 0x9f000000, 0x0f000000),  # by element / shift imm / modimm
        ('advsimd-scalar', 0xdf000000, 0x5e000000),   # 01 U 11110 ...
        ('advsimd-scalar-f', 0xdf000000, 0x5f000000),  # scalar by element / shift imm
        ('fp-scalar', 0x5f000000, 0x1e000000),
        ('fp-dp3', 0x5f000000, 0x1f000000),
        ('crypto', 0xff000000, 0xce000000),
        ('crypto-aes-sha', 0xff000000, 0x4e000000),
        ('ldst-simd-struct', 0xbf000000, 0x0c000000),
        ('ldst-simd-struct-s', 0xbf000000, 0x0d000000),
    ],
}

# v1's general-purpose (base) instruction set, by class. Words are kept when v1 decodes them
# (`diffstep --decode` = `b`), minus BASE_EXCLUDE. Small subspaces that matter (system registers v1
# executes, hints, barriers, exclusives, atomics) get their own rows so that they are sampled.
SYSREG_KEEP = ('nzcv', 'fpcr', 'fpsr', 'tpidr_el0', 'dczid_el0', 'midr_el1', 'tpidrro_el0', 'ctr_el0',
               'cntvct_el0', 'cntfrq_el0', 'dit', 'ssbs', 'tco', 'rndr', 'rndrrs', 'fpmr')
BASE_SPACES = {
    'base-dpimm': [
        ('dp-imm', 0x1c000000, 0x10000000),             # ADR/ADRP, add/sub/logical/mov-wide/bitfield/extract imm
        ('adr', 0x1f000000, 0x10000000),
    ],
    'base-dpreg': [
        ('dp-reg', 0x0e000000, 0x0a000000),             # logical/add-sub shifted/extended, adc, ccmp, csel, dp1/2/3
        ('dp-2src-crc', 0x7fe00000, 0x1ac00000),
        ('dp-1src', 0x7fff0000, 0x5ac00000),
        ('dp-3src', 0x7f000000, 0x1b000000),
        ('ccmp', 0x3fe00410, 0x3a400000),
        ('csel', 0x3fe00800, 0x1a800000),
        ('adc', 0x1fe0fc00, 0x1a000000),
    ],
    'base-branch': [
        ('b-bl', 0x7c000000, 0x14000000),
        ('b.cond', 0xff000010, 0x54000000),
        ('cbz', 0x7e000000, 0x34000000),
        ('tbz', 0x7e000000, 0x36000000),
        ('br-blr-ret', 0xff9ffc1f, 0xd61f0000),
        ('br-pac', 0xfe000000, 0xd6000000),             # BRAA..RETAB: v1 does not decode these
    ],
    'base-ldst': [
        ('ldst', 0x0a000000, 0x08000000),               # every load/store class (struct LD/ST dropped below)
        ('ldst-gpr-imm', 0x3f000000, 0x39000000),
        ('ldst-gpr-unscaled-idx-reg', 0x3f000000, 0x38000000),
        ('ldst-pair', 0x3e000000, 0x28000000),
        ('ldst-simd-reg', 0x3e000000, 0x3c000000),
        ('ldst-simd-pair', 0x3e000000, 0x2c000000),
        ('literal', 0x3b000000, 0x18000000),
        ('excl-ordered', 0x3f000000, 0x08000000),       # LDXR/STXR/LDAR/STLR/CAS/CASP/LDXP/STXP
        ('lse-rcpc', 0x3f200c00, 0x38200000),           # LD<op>/ST<op>/SWP/LDAPR
        ('rcpc-unscaled', 0x3f200c00, 0x19000000),      # STLUR/LDAPUR
        ('prfm', 0xff000000, 0xf9000000),
    ],
    'base-fp': [
        ('fp-scalar', 0x5f000000, 0x1e000000),          # FP data-processing, compare, conversions, FMOV
        ('fp-dp3', 0x5f000000, 0x1f000000),
        ('fmov-gpr', 0x7f20fc00, 0x1e200000),
    ],
    'base-sys': [
        ('sys', 0xffc00000, 0xd5000000),                 # system: hints, barriers, MRS/MSR, ...
        ('hint', 0xfffff01f, 0xd503201f),
        ('barrier', 0xfffff01f, 0xd503301f),
        ('mrs-msr-nzcv', 0xffdfffe0, 0xd51b4200),
        ('mrs-msr-fpcr', 0xffdfffe0, 0xd51b4400),
        ('mrs-msr-fpsr', 0xffdfffe0, 0xd51b4420),
        ('mrs-msr-tpidr', 0xffdfffe0, 0xd51bd040),
        ('mrs-dczid', 0xffffffe0, 0xd53b00e0),
        ('mrs-midr', 0xffffffe0, 0xd5380000),
        ('mrs-other', 0xfff00000, 0xd5300000),
        ('dc-zva', 0xffffffe0, 0xd50b7420),
        ('exc', 0xff000000, 0xd4000000),                 # BRK, UDF-like, HLT; SVC dropped below
        ('udf', 0xffff0000, 0x00000000),
    ],
}
BASE_SPACES['base-pcrel'] = [                         # the PC-relative data instructions
    ('adr', 0x1f000000, 0x10000000),
    ('literal', 0x3b000000, 0x18000000),
]
BASE_SPACES['base'] = [r for k in ('base-dpimm', 'base-dpreg', 'base-branch', 'base-ldst', 'base-fp', 'base-sys')
                       for r in BASE_SPACES[k]]
SPACES.update(BASE_SPACES)


def base_excluded(w):
    """Words a base run never executes: SVC (a real system call in the runner), MSR to SVCR (would
    switch the runner into SME streaming mode), AdvSIMD structure loads/stores (tested with v1's
    SIMD classes), and UDF #0 (v1 does not decode it)."""
    if (w & 0xffe0001f) == 0xd4000001:                       # SVC
        return True
    if (w & 0xfff00000) == 0xd5100000 and ((w >> 5) & 0x7fff) in (0x5a12, 0x5a16):   # MSR SVCR / SMPRI?
        return True
    if (w & 0xbe000000) == 0x0c000000:                       # LD1-4/ST1-4 (structures)
        return True
    return False


# ----------------------------------------------------------------------------- backends

class Pipe:
    """A line-in/line-out coprocess."""

    def __init__(self, argv, env=None):
        self.argv = argv
        self.p = subprocess.Popen(argv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1 << 16, env=env)

    def run(self, lines):
        out = []

        def writer():
            try:
                for l in lines:
                    self.p.stdin.write(l + '\n')
                self.p.stdin.flush()
            except BrokenPipeError:
                pass

        t = threading.Thread(target=writer)
        t.start()
        for _ in lines:
            l = self.p.stdout.readline()
            if not l:
                raise RuntimeError('backend died: %s' % ' '.join(self.argv))
            out.append(l.rstrip('\n'))
        t.join()
        return out

    def close(self):
        try:
            self.p.stdin.close()
        except Exception:
            pass
        self.p.wait()


class LeanBackend:
    name = 'lean'

    def __init__(self, ext, hwcap=None, midr=0):
        """hwcap: (AT_HWCAP, AT_HWCAP2) of the CPU to run on, else `Cpu.full`; midr: its MIDR_EL1."""
        if hwcap:
            extra = ['--hwcap', '%x' % hwcap[0], '%x' % hwcap[1], '%x' % midr]
        else:
            extra = ['--midr', '%x' % midr]
        self.pipe = Pipe([LEAN_EXE, ext] + extra)

    def run(self, cases):
        return [Result.parse(l) for l in self.pipe.run([c.line() for c in cases])]


class QemuBackend:
    name = 'qemu'

    def __init__(self, cpu='max'):
        self.cpu = cpu
        self.pipe = Pipe([QEMU, '-cpu', cpu, RUNNER])

    @staticmethod
    def info(cpu):
        """(AT_HWCAP, AT_HWCAP2, MIDR_EL1) the guest sees on this CPU model."""
        f = subprocess.run([QEMU, '-cpu', cpu, RUNNER, '--hwcap'], capture_output=True, text=True,
                           check=True).stdout.split()
        return int(f[0], 16), int(f[1], 16), int(f[2], 16) if len(f) > 2 else 0

    def run(self, cases):
        return [Result.parse(l) for l in self.pipe.run([c.line() for c in cases])]


class DeviceBackend:
    """The same runner, natively on a real AArch64 Linux/Android device. The runner is static, so it
    needs no libc on the device. Two transports:
      adb (default): ADB_SERIAL selects the device, ADB overrides the adb binary; the runner goes to
                     /data/local/tmp.
      ssh: DEVICE_SSH=user@host (SSH overrides the ssh binary, SCP the scp binary, DEVICE_DIR the
           directory, default /tmp); for a Linux board such as a Raspberry Pi.
    PAC_OFF (class attribute, set by `--pac off`) makes the runner disable the pointer-authentication
    keys (PR_PAC_SET_ENABLED_KEYS), the configuration v1 models.
    DEVICE_CPUS=MASK (hex, e.g. f0) pins every runner invocation, --hwcap/--info included, to those
    cores with `taskset`, so a big.LITTLE phone can be tested one core type at a time and MIDR_EL1
    is the pinned core's."""
    name = 'device'
    PAC_OFF = False

    @staticmethod
    def ssh_host():
        return os.environ.get('DEVICE_SSH')

    @classmethod
    def path(cls):
        if cls.ssh_host():
            return os.environ.get('DEVICE_DIR', '/tmp') + '/difftest-runner'
        return '/data/local/tmp/difftest-runner'

    @staticmethod
    def adb():
        a = [os.environ.get('ADB', 'adb')]
        return a + (['-s', os.environ['ADB_SERIAL']] if os.environ.get('ADB_SERIAL') else [])

    @staticmethod
    def ssh_opts():
        """One shared connection (ControlMaster) for every ssh and scp call of a run: some boards
        rate-limit new ssh connections (a Raspberry Pi refused them after a burst of five), and a run
        makes several."""
        return ['-o', 'BatchMode=yes', '-o', 'ControlMaster=auto', '-o', 'ControlPersist=600',
                '-o', 'ControlPath=' + os.path.expanduser('~/.ssh/difftest-%C')]

    @classmethod
    def shell(cls, interactive=False):
        """argv prefix that runs a command on the device (stdin/stdout passed through)."""
        h = cls.ssh_host()
        if h:
            return [os.environ.get('SSH', 'ssh')] + cls.ssh_opts() + [h]
        return cls.adb() + ['shell'] + (['-T'] if interactive else [])

    @staticmethod
    def pin():
        m = os.environ.get('DEVICE_CPUS')
        return ['taskset', m] if m else []

    @classmethod
    def describe(cls):
        h = cls.ssh_host()
        # the transport only: a device's serial number or network address does not go into reports
        d = 'ssh' if h else 'adb'
        return d + ((' cpus ' + os.environ['DEVICE_CPUS']) if os.environ.get('DEVICE_CPUS') else '')

    @classmethod
    def push(cls):
        h = cls.ssh_host()
        if h:
            subprocess.run([os.environ.get('SCP', 'scp'), '-q'] + cls.ssh_opts() + [RUNNER, '%s:%s' % (h, cls.path())],
                           check=True, capture_output=True)
        else:
            subprocess.run(cls.adb() + ['push', RUNNER, cls.path()], check=True, capture_output=True)
        subprocess.run(cls.shell() + ['chmod', '755', cls.path()], check=True)

    @classmethod
    def info(cls):
        """(AT_HWCAP, AT_HWCAP2, MIDR_EL1) of the device."""
        f = subprocess.run(cls.shell() + cls.pin() + [cls.path(), '--hwcap'], capture_output=True,
                           text=True, check=True).stdout.split()
        return int(f[0], 16), int(f[1], 16), int(f[2], 16) if len(f) > 2 else 0

    @classmethod
    def info_line(cls):
        return subprocess.run(cls.shell() + cls.pin() + [cls.path(), '--info'] + (['--pac-off'] if cls.PAC_OFF else []),
                              capture_output=True, text=True).stdout.strip()

    def __init__(self):
        self.pipe = Pipe(self.shell(interactive=True) + self.pin() + [self.path()] + (['--pac-off'] if self.PAC_OFF else []))

    def run(self, cases):
        return [Result.parse(l) for l in self.pipe.run([c.line() for c in cases])]


class SailBackend:
    """Sail-ARM (Armv9.4, from Arm's ASL) under Isla: ../runner (sailstep). EL0, MMU on with
    identity-mapped 4 KiB pages carrying the case's permissions; exceptions come back as
    `exc:EC:ISS` (ESR_EL1), Isla failures as `err:...`."""
    name = 'sail'

    def __init__(self):
        self.pipe = Pipe([SAILSTEP, SAIL_IR, SAIL_CFG, str(SAIL_THREADS)])
        self.clamps = 0          # cases where an integer beyond +-2^126 was represented mod 2^125
        self.perturb = os.environ.get('SAIL_PERTURB')   # self-check: corrupt the Sail-side input

    def run(self, cases):
        if self.perturb:
            pc = []
            for c in cases:
                c = c.copy()
                if self.perturb == 'v0':
                    c.v[0] ^= 1
                elif self.perturb == 'fpsr':
                    c.fpsr ^= 0x10
                pc.append(c)
            cases = pc
        out = self.pipe.run([c.line() for c in cases])
        self.clamps += sum(1 for l in out if ' clamp=' in l)
        return [Result.parse(l) for l in out]


def arming_word(c):
    """The load-exclusive with which the runner arms the monitor before a store-exclusive at a
    readable, aligned address (qemu/runner.c), or None."""
    w = c.word
    rn = (w >> 5) & 31
    base = c.sp if rn == 31 else c.x[rn]

    def readable(a, n):
        if not (MEMBASE <= a and a + n <= MEMBASE + len(c.perms) * 0x1000):
            return False
        return all(c.perms[p] in 'wr' for p in range((a - MEMBASE) // 0x1000, (a + n - 1 - MEMBASE) // 0x1000 + 1))
    if (w & 0x3fe00000) == 0x08000000:
        n = 1 << (w >> 30)
        if base % n == 0 and readable(base, n):
            return 0x085f7c00 | (w & 0xc0000000) | (rn << 5) | 31
    elif (w & 0xbfe00000) == 0x88200000:
        n = 16 if (w >> 30) & 1 else 8
        if base % n == 0 and readable(base, n):
            return 0x887f0000 | (w & 0x40000000) | (9 << 10) | (rn << 5) | 31
    return None


class UnicornBackend:
    name = 'unicorn'

    def __init__(self):
        sys.path.insert(0, UNICORN_PATH)
        import unicorn
        from unicorn import arm64_const as A
        self.U, self.A = unicorn, A
        self.uc = unicorn.Uc(unicorn.UC_ARCH_ARM64, unicorn.UC_MODE_ARM)
        self.uc.ctl_set_cpu_model(A.UC_CPU_ARM64_MAX)
        self.code_page = None
        self.uc.reg_write(A.UC_ARM64_REG_CPACR_EL1, 3 << 20)
        self.X = [getattr(A, 'UC_ARM64_REG_X%d' % i) for i in range(29)] + [A.UC_ARM64_REG_X29, A.UC_ARM64_REG_X30]
        self.Q = [getattr(A, 'UC_ARM64_REG_Q%d' % i) for i in range(32)]

    def run(self, cases):
        return [self.run1(c) for c in cases]

    def run1(self, c):
        U, A, uc = self.U, self.A, self.uc
        prot = {'w': U.UC_PROT_READ | U.UC_PROT_WRITE, 'r': U.UC_PROT_READ, 'n': U.UC_PROT_NONE}
        # code: two pages ending with the test word's page (the arming word may sit just before it)
        cp = (c.pc & ~0xfff) - 0x1000
        if cp != self.code_page:
            if self.code_page is not None:
                uc.mem_unmap(self.code_page, 0x2000)
            uc.mem_map(cp, 0x2000, U.UC_PROT_READ | U.UC_PROT_EXEC)
            self.code_page = cp
        uc.mem_write(cp, bytes(0x2000))
        uc.mem_write(c.pc, c.word.to_bytes(4, 'little'))
        mapped = []
        init = bytearray(len(c.perms) * 0x1000)
        init[WOFF:WOFF + WLEN] = c.win
        for i, p in enumerate(c.perms):
            if p == 'u':
                continue
            a = MEMBASE + i * 0x1000
            uc.mem_map(a, 0x1000, U.UC_PROT_ALL)
            uc.mem_write(a, bytes(init[i * 0x1000:(i + 1) * 0x1000]))
            uc.mem_protect(a, 0x1000, prot[p])
            mapped.append(a)
        for i in range(31):
            uc.reg_write(self.X[i], c.x[i])
        uc.reg_write(A.UC_ARM64_REG_SP, c.sp)
        uc.reg_write(A.UC_ARM64_REG_NZCV, c.nzcv << 28)
        uc.reg_write(A.UC_ARM64_REG_FPCR, 0)
        uc.reg_write(A.UC_ARM64_REG_FPSR, c.fpsr)
        for i in range(32):
            uc.reg_write(self.Q[i], c.v[i])
        uc.reg_write(A.UC_ARM64_REG_TPIDR_EL0, c.tpidr)
        status = 'ok'
        arm = arming_word(c)
        if arm:
            # arm the exclusive monitor as the runner does: a load-exclusive (Rt = XZR, Rt2 = x9) at
            # the same address, executed just before; x9 is then restored
            uc.mem_write(c.pc - 4, arm.to_bytes(4, 'little'))
            try:
                uc.emu_start(c.pc - 4, c.pc, count=1)
            except U.UcError as e:
                status = 'harness:arm:' + str(e).replace(' ', '_')
            uc.reg_write(self.X[9], c.x[9])
        try:
            if status == 'ok':
                uc.emu_start(c.pc, c.pc + 4, count=1)
        except U.UcError as e:
            status = 'uc:' + str(e).replace(' ', '_')
            # Unicorn fetches the branch target before it stops: a fetch fault away from the test
            # word is the landing, as in the runner
            if e.errno in (U.UC_ERR_FETCH_UNMAPPED, U.UC_ERR_FETCH_PROT, U.UC_ERR_FETCH_UNALIGNED) and \
                    uc.reg_read(A.UC_ARM64_REG_PC) != c.pc:
                status = 'ok'
        r = Result()
        r.id = str(c.id)
        r.status = status
        r.pc = uc.reg_read(A.UC_ARM64_REG_PC)
        r.x = [uc.reg_read(self.X[i]) for i in range(31)]
        r.sp = uc.reg_read(A.UC_ARM64_REG_SP)
        r.nzcv = (uc.reg_read(A.UC_ARM64_REG_NZCV) >> 28) & 15
        r.fpsr = uc.reg_read(A.UC_ARM64_REG_FPSR)
        r.v = [uc.reg_read(self.Q[i]) for i in range(32)]
        r.tpidr = uc.reg_read(A.UC_ARM64_REG_TPIDR_EL0)
        diffs = []
        for a in mapped:
            uc.mem_protect(a, 0x1000, U.UC_PROT_ALL)
            cur = uc.mem_read(a, 0x1000)
            base = a - MEMBASE
            if bytes(cur) == bytes(init[base:base + 0x1000]):
                uc.mem_unmap(a, 0x1000)
                continue
            for k in range(0x1000):
                if cur[k] != init[base + k]:
                    diffs.append('%04x:%02x' % (base + k, cur[k]))
            uc.mem_unmap(a, 0x1000)
        r.mem = ','.join(diffs) if diffs else '-'
        r.raw = None
        return r

    def close(self):
        pass


# ----------------------------------------------------------------------------- comparison

def compare(case, lean, emu):
    """Return (kind, details). kind: match, both_fault, lean_faults, emu_faults, mismatch."""
    if not lean.ok and not emu.ok:
        return 'both_fault', '%s / %s' % (lean.status, emu.status)
    if not lean.ok:
        return 'lean_faults', lean.status
    if not emu.ok:
        return 'emu_faults', emu.status
    d = []
    if lean.pc != emu.pc:
        d.append('pc: lean %x emu %x' % (lean.pc, emu.pc))
    for i in range(31):
        if lean.x[i] != emu.x[i]:
            d.append('x%d: lean %016x emu %016x' % (i, lean.x[i], emu.x[i]))
    if lean.sp != emu.sp:
        d.append('sp: lean %016x emu %016x' % (lean.sp, emu.sp))
    if lean.nzcv != emu.nzcv:
        d.append('nzcv: lean %x emu %x' % (lean.nzcv, emu.nzcv))
    if (lean.fpsr ^ emu.fpsr) & FPSR_MASK:
        d.append('fpsr: lean %08x emu %08x' % (lean.fpsr & FPSR_MASK, emu.fpsr & FPSR_MASK))
    for i in range(32):
        if lean.v[i] != emu.v[i]:
            d.append('v%d: lean %032x emu %032x' % (i, lean.v[i], emu.v[i]))
    if lean.mem != emu.mem:
        d.append('mem: lean %s emu %s' % (lean.mem[:200], emu.mem[:200]))
    if lean.tpidr is not None and emu.tpidr is not None and lean.tpidr != emu.tpidr:
        d.append('tpidr_el0: lean %016x emu %016x' % (lean.tpidr, emu.tpidr))
    for side in (lean, emu):
        if d and getattr(side, 'raw', None) and ' clamp=' in side.raw:
            d.append('note: Sail used an integer beyond +-2^126 (Isla i128 limit), result may be unreliable')
    return ('mismatch' if d else 'match'), d


def tbi(a):
    """The address a branch to `a` lands at under Linux's TCR_EL1.TBI0 = 1 (AArch64.BranchAddr):
    bits 63:56 replaced by copies of bit 55."""
    return (a & ((1 << 56) - 1)) | (0xff << 56 if (a >> 55) & 1 else 0)


def xpac_strip(a, tbid=False, va=48):
    """AArch64 Strip() of an instruction address at EL0 with a `va`-bit VA (TCR_EL1.T0SZ = 64 - va):
    bits 54:va become copies of bit 55 and the top byte is kept when top-byte-ignore applies to
    instruction addresses (TBI0 = 1, TBID0 = 0, Sail's configuration); with TBID0 = 1 bits 63:va are
    replaced (qemu-user does this). Linux uses va = 39 (Android's 4 KiB-page kernels, e.g. the
    Pixel 11's), 42, 47 or 48."""
    hi = 64 if tbid else 55
    m = ((1 << hi) - 1) & ~((1 << va) - 1)
    return (a & ~m) | (m if (a >> 55) & 1 else 0)


def store_exclusive_rs(w):
    """The status register Rs of a store-exclusive (STXR/STLXR{,B,H}, STXP/STLXP), else None."""
    if (w & 0x3fe00000) == 0x08000000 or (w & 0xbfe00000) == 0x88200000:
        return (w >> 16) & 31
    return None


def explain(c, l, e, details):
    """A known cause for a value mismatch, or '' (unexplained)."""
    fields = {x.split(':')[0] for x in details if not x.startswith('note')}
    if any(x.startswith('note: Sail used an integer') for x in details):
        return 'Isla integer limit (clamp counter > 0; a harness limit, see sailcheck/RESULTS.md section 4)'
    if fields == {'pc'} and l.pc >> 56 and e.pc == tbi(l.pc):
        return 'TBI: branch to a tagged address (v1 keeps the tag in PC; Linux EL0 has TBI0 = 1)'
    w = c.word
    if (w & 0x3f20cc00) == 0x38204000 and fields <= {'mem'} | {'x%d' % (w & 31)}:
        return 'LD/ST SMIN/SMAX: Unicorn (QEMU 5) compares unsigned (Lean, qemu 10 and Sail agree)'
    if w == 0xd50320ff and fields == {'x30'} and e.x[30] in {xpac_strip(l.x[30], t, va) for t in (False, True)
                                                             for va in (39, 42, 47, 48, 52)}:
        return 'XPACLRI strips the PAC field on a CPU with FEAT_PAuth (keys enabled or not); v1: NOP'
    rs = store_exclusive_rs(w)
    if rs is not None and 'mem' in fields and e.mem == '-' and (
            (rs != 31 and fields <= {'mem', 'x%d' % rs} and e.x[rs] == 1 and l.x[rs] == 0)
            or (rs == 31 and fields == {'mem'})):   # status discarded into WZR: only the store shows
        return ('store-exclusive failed spuriously on the device (status 1, nothing stored), which the '
                'architecture allows; v1 models it with State.exclFails, empty here')
    if (w & 0xfffffd1f) == 0xd503211f and fields <= {'x17', 'x30'}:
        # PACIA1716, PACIB1716, AUTIA1716, AUTIB1716, PACIAZ, PACIASP, ... (CRm = 0001 or 0011)
        return 'PAC hint with the keys enabled (Linux default): the CPU signs/authenticates; v1: NOP'
    if (w & 0xffffffe0) == 0xd5380000 and len(fields) == 1:
        return 'MIDR_EL1 value (a CPU parameter of v2; the oracle reports its own)'
    if (w & 0xffffffe0) == 0xd50b7420 and fields == {'mem'}:
        return 'DC ZVA block size (DCZID_EL0.BS; v1 pins 64 bytes)'
    if (w & 0xffffffe0) == 0xd53b00e0 and len(fields) == 1:
        return 'DCZID_EL0 value (v1 pins 4)'
    return ''


def lean_fault_reason(c, l):
    """Short reason for a Lean-only fault: the Exception text up to its first parenthesis, plus
    `tagged` when the instruction's base register (Rn, or the branch register) has a nonzero top
    byte (the emulators apply TBI, v1 does not), `sp-misaligned` for a misaligned SP base."""
    st = l.status.split('(')[0][:70]
    w = c.word
    if (w & 0xffffffe0) == 0xd50b7420:                      # DC ZVA, Xt
        if (w & 31) != 31 and c.x[w & 31] >> 56:
            st += ' [tagged address]'
        return st
    if ((w >> 25) & 5 == 4 and not is_lit(w)) or is_breg(w):
        rn = (w >> 5) & 31
        base = c.sp if rn == 31 else c.x[rn]
        ea = regoffset_address(c)
        if base >> 56:
            st += ' [tagged base]'
        elif ea is not None and ea >> 56 and not (ea >> 48) & 0xff:
            st += ' [tagged address: base + offset register]'
        elif rn == 31 and c.sp & 15:
            st += ' [sp misaligned]'
        elif is_store_exclusive(w) and arming_word(c) is None and 'permission' in st:
            st += ' [store-exclusive, monitor not armed: IMPDEF]'
    return st


def is_store_exclusive(w):
    return (w & 0x3fe00000) == 0x08000000 or (w & 0xbfe00000) == 0x88200000


def regoffset_address(c):
    """Effective address of a load/store (register offset) form, else None."""
    w = c.word
    if (w & 0x3b200c00) != 0x38200800:
        return None
    rn, rm = (w >> 5) & 31, (w >> 16) & 31
    base = c.sp if rn == 31 else c.x[rn]
    xm = 0 if rm == 31 else c.x[rm]
    opt = (w >> 13) & 7
    scale = (w >> 30) & 3
    if (w >> 26) & 1 and (w >> 23) & 1 and scale == 0:
        scale = 4                                   # SIMD&FP Q register
    if opt & 3 == 2:
        xm &= 0xffffffff
        if opt & 4 and xm >> 31:
            xm -= 1 << 32
    elif opt & 4 and xm >> 63:
        xm -= 1 << 64
    sh = scale if (w >> 12) & 1 else 0
    return (base + (xm << sh)) & M64


def short_emu(st):
    if st.startswith('sig:'):
        return {'4': 'SIGILL', '11': 'SIGSEGV', '7': 'SIGBUS', '5': 'SIGTRAP', '8': 'SIGFPE'}.get(st.split(':')[1], st)
    return st[:22]


def fields_of(kind, details):
    if kind != 'mismatch':
        return kind
    return ','.join(sorted({d.split(':')[0] for d in details}))


# ----------------------------------------------------------------------------- disassembly

def disasm(words):
    """{word: 'mnemonic operands'} via llvm-mc (all features); '?' for invalid."""
    words = sorted(set(words))
    res = {}
    for k in range(0, len(words), 5000):
        chunk = words[k:k + 5000]
        src = '\n'.join(' '.join('0x%02x' % b for b in w.to_bytes(4, 'little')) for w in chunk)
        p = subprocess.run([LLVM_MC, '--disassemble', '-triple=aarch64', '-mattr=+all', '-show-encoding'],
                           input=src, capture_output=True, text=True)
        for l in p.stdout.splitlines():
            if '// encoding:' not in l:
                continue
            asm, enc = l.split('// encoding:')
            bs = [int(t, 16) for t in enc.strip().strip('[]').split(',')]
            w = int.from_bytes(bytes(bs), 'little')
            res[w] = ' '.join(asm.split())
    return {w: res.get(w, '?') for w in words}


def mnemonic(asm):
    return asm.split()[0] if asm and asm != '?' else '?'


# ----------------------------------------------------------------------------- reduction

def reduce_case(case, lean_b, emu_b, kind0):
    """Greedy: zero every input not needed to reproduce a non-match of the same kind."""
    def still(c):
        l = lean_b.run([c])[0]
        e = emu_b.run([c])[0]
        k, _ = compare(c, l, e)
        return k == kind0

    c = case.copy()
    for attr, n in (('x', 31), ('v', 32)):
        for i in range(n):
            arr = getattr(c, attr)
            if arr[i] == 0:
                continue
            t = c.copy()
            getattr(t, attr)[i] = 0
            if still(t):
                c = t
    for attr in ('nzcv', 'fpsr'):
        if getattr(c, attr):
            t = c.copy()
            setattr(t, attr, 0)
            if still(t):
                c = t
    if any(c.win):
        t = c.copy()
        t.win = bytes(WLEN)
        if still(t):
            c = t
    if c.perms != 'ww':
        t = c.copy()
        t.perms = 'ww'
        if still(t):
            c = t
    return c


# ----------------------------------------------------------------------------- driver

def lean_decode_filter(ext, words):
    """Map word -> '1' (extension decodes, v1 rejects), 'b' (v1 decodes), '0' (neither)."""
    p = subprocess.run([LEAN_EXE, ext, '--decode'], input='\n'.join('%08x' % w for w in words) + '\n',
                       capture_output=True, text=True, check=True)
    return dict(zip(words, p.stdout.split()))


def form_key(asm):
    """Instruction form: mnemonic plus operand shapes (register numbers and immediates erased)."""
    import re
    if asm == '?':
        return '?'
    k = re.sub(r'\b([vqdshbwx])\d+', r'\1', asm)
    k = re.sub(r'#-?(0x)?[0-9a-f.]+', '#', k)
    k = re.sub(r'\[\d+\]', '[i]', k)
    if BASE:
        # system registers: name only the ones v1 (or Linux, for user space) gives a meaning
        m = re.match(r'(mrs (?:x|xzr), |msr )([A-Za-z0-9_]+)(.*)', k)
        if m:
            name = m.group(2).lower()
            k = m.group(1) + (name if name in SYSREG_KEEP else 'sysreg') + m.group(3)
        k = re.sub(r'\b(hint) #0x[0-9a-f]+', r'\1 #', k)
    return k


def stratify(rng, pool, want, mnemonics=None):
    """Pick `want` words round-robin over instruction forms, so every form is covered."""
    asm = disasm([w for _, w in pool])
    forms = defaultdict(list)
    for nm, w in pool:
        if mnemonics and mnemonic(asm[w]) not in mnemonics:
            continue
        forms[form_key(asm[w])].append((nm, w))
    for v in forms.values():
        rng.shuffle(v)
    out = []
    keys = sorted(forms)
    i = 0
    full = {k: list(v) for k, v in forms.items()}
    while len(out) < want and keys:
        k = keys[i % len(keys)]
        if not forms[k]:
            # every form gets its share: reuse its words (with fresh random states) once exhausted
            forms[k] = list(full[k])
            rng.shuffle(forms[k])
        out.append(forms[k].pop())
        i += 1
    print('%d forms in the sampled pool of %d words' % (len(keys), len(pool)), file=sys.stderr)
    rng.shuffle(out)
    return out


def gen_words(args, rng):
    """List of (specname, word)."""
    specs = []
    if args.spec == 'v1':
        specs = V1_SPECS
    elif args.spec:
        for s in args.spec.split(','):
            if os.path.exists(s):
                for l in open(s):
                    l = l.split('#')[0].strip()
                    if l:
                        m, v = parse_spec_line(l.split()[0])
                        specs.append((l, m, v))
            else:
                m, v = parse_spec_line(s)
                specs.append((s, m, v))
    if args.space:
        specs = SPACES[args.space]
    words = []
    per = max(1, args.n // max(1, len(specs)))
    if BASE:
        # sample each row of the base space alike, keep the words v1 decodes, stratify over forms;
        # the pool is large so that rare forms (sp/zr operands, every condition) are in it
        pool = []
        rows = max(2000, args.pool // len(specs))
        for nm, m, v in specs:
            cand = [rand_word(rng, m, v) for _ in range(rows)]
            cand = [alias(rng, w) for w in cand]
            dec = lean_decode_filter(args.ext, cand)
            pool += [(nm, w) for w in cand if dec[w] == 'b' and not base_excluded(w)]
        return stratify(rng, pool, args.n, set(args.mnemonics.split(',')) if args.mnemonics else None)
    if args.space or args.ext_only:
        # sample the space and keep words the extension decodes (v1 rejects)
        want = args.n * 4
        tries = 0
        pool = []
        if args.mnemonics:
            want = args.n * 40
        while len(pool) < want and tries < 200:
            cand = [(nm, alias(rng, rand_word(rng, m, v))) for (nm, m, v) in specs for _ in range(max(2000, per * 4))]
            dec = lean_decode_filter(args.ext, [w for _, w in cand])
            pool += [(nm, w) for nm, w in cand if dec[w] == '1']
            tries += 1
        return stratify(rng, pool, args.n, set(args.mnemonics.split(',')) if args.mnemonics else None)
    for nm, m, v in specs:
        cand = [rand_word(rng, m, v) for _ in range(per * 8 if args.base_only else per)]
        if args.base_only:
            dec = lean_decode_filter(args.ext, cand)
            cand = [w for w in cand if dec[w] == 'b'][:per]
        words += [(nm, w) for w in cand]
    return words


def make_backends(names, cpu):
    bs = []
    for n in names:
        if n == 'qemu':
            bs.append(QemuBackend(cpu))
        elif n == 'unicorn':
            bs.append(UnicornBackend())
        elif n == 'sail':
            bs.append(SailBackend())
        elif n == 'device':
            bs.append(DeviceBackend())
        else:
            raise SystemExit('unknown backend ' + n)
    return bs


def cmd_run(args):
    global VMODE, BASE, SP_MISALIGN
    VMODE = args.vmode
    BASE = bool(args.space and args.space.startswith('base'))
    SP_MISALIGN = args.sp_misalign
    if args.pac == 'off':
        DeviceBackend.PAC_OFF = True
        if 'pauth' not in args.cpu:
            args.cpu += ',pauth=off'      # qemu-user ignores PR_PAC_SET_ENABLED_KEYS
    rng = random.Random(args.seed)
    t0 = time.time()
    words = gen_words(args, rng)
    cases = []
    specname = {}
    for i, (nm, w) in enumerate(words):
        c = rand_state(rng, Case(i, w))
        cases.append(c)
        specname[i] = nm
    print('%d cases (%d distinct words), generated in %.1fs' % (len(cases), len({c.word for c in cases}),
                                                               time.time() - t0), file=sys.stderr)
    hw = None
    midr = 0
    devinfo = None
    if 'device' in args.backends.split(','):
        # a real CPU: push the runner, and gate v2 with the device's own AT_HWCAP bits
        DeviceBackend.push()
        h, h2, midr = DeviceBackend.info()
        hw = (h, h2)
        devinfo = DeviceBackend.info_line()
        print('device (%s): %s' % (DeviceBackend.describe(), devinfo), file=sys.stderr)
    elif args.cpu != 'max':
        # gate v2 like the emulated CPU: Lean runs on a Cpu with the model's AT_HWCAP bits
        h, h2, midr = QemuBackend.info(args.cpu)
        hw = (h, h2)
        print('cpu %s: HWCAP %x HWCAP2 %x MIDR %x' % (args.cpu, h, h2, midr), file=sys.stderr)
    else:
        midr = QemuBackend.info(args.cpu)[2]
    lean = LeanBackend(args.ext, hw, midr)
    emus = make_backends(args.backends.split(','), args.cpu)
    B = 2000
    lres, eres = [], {e.name: [] for e in emus}
    for k in range(0, len(cases), B):
        chunk = cases[k:k + B]
        lres += lean.run(chunk)
        for e in emus:
            eres[e.name] += e.run(chunk)
        print('  %d/%d  %.0fs' % (min(k + B, len(cases)), len(cases), time.time() - t0), file=sys.stderr)
    asm = disasm([c.word for c in cases])

    if 'device' in args.backends.split(','):
        args.cpu = 'device'
    report = {'ext': args.ext, 'n': len(cases), 'seed': args.seed, 'cpu': args.cpu, 'backends': {},
              'spec': args.spec or args.space, 'pac': args.pac, 'midr': '%x' % midr,
              'forms': len({form_key(asm[c.word]) for c in cases}),
              'mnemonics': len({mnemonic(asm[c.word]) for c in cases})}
    if devinfo:
        report['device'] = {'transport': DeviceBackend.describe(), 'info': devinfo}
    lines = []
    lines.append('# difftest run: ext=%s cases=%d seed=%d spec=%s backends=%s cpu=%s pac=%s' %
                 (args.ext, len(cases), args.seed, args.spec or args.space, args.backends, args.cpu, args.pac))
    lines.append('# %d instruction forms, %d mnemonics; Lean MIDR_EL1 %x%s' % (
        report['forms'], report['mnemonics'], midr, ('; device ' + devinfo) if devinfo else ''))
    pc0 = PC_BASE if BASE else PC
    pcs = Counter('default' if c.pc == pc0 else 'other' for c in cases)
    if pcs['other']:
        lines.append('# PC: %d cases at the default %x, %d elsewhere' % (pcs['default'], pc0, pcs['other']))
    for e in emus:
        kinds = Counter()
        bf = Counter()
        lf_reasons = Counter()
        mm_explained = Counter()
        by_mn = defaultdict(Counter)
        examples = {}
        for c, l, r in zip(cases, lres, eres[e.name]):
            k, d = compare(c, l, r)
            kinds[k] += 1
            mn = mnemonic(asm[c.word])
            key = (k, mn, fields_of(k, d) if k == 'mismatch' else (lean_fault_reason(c, l) if k == 'lean_faults' else r.status.split(':')[0] if k == 'emu_faults' else ''))
            if k == 'lean_faults':
                lf_reasons[key[2]] += 1
            if k == 'mismatch':
                mm_explained[explain(c, l, r, d) or 'UNEXPLAINED: ' + fields_of(k, d)] += 1
            by_mn[mn][k] += 1
            if k == 'both_fault':
                bf[(mn if mn != '?' else '?(llvm: invalid)', l.status.split('(')[0][:60], short_emu(r.status))] += 1
            if k in ('mismatch', 'emu_faults', 'lean_faults') and key not in examples:
                examples[key] = (c, l, r, d)
        report['backends'][e.name] = {'kinds': dict(kinds),
                                      'by_mnemonic': {m: dict(v) for m, v in by_mn.items()}}
        lines.append('')
        lines.append('## %s: %s' % (e.name, ', '.join('%s %d' % kv for kv in sorted(kinds.items()))))
        if hasattr(e, 'clamps'):
            lines.append('(sail: %d case(s) used an integer beyond +-2^126, represented mod 2^125 with its sign; see runner)' % e.clamps)
            report['backends'][e.name]['clamps'] = e.clamps
        lines.append('')
        lines.append('both-fault reasons (mnemonic, lean status, emulator status): count')
        for kk, n in sorted(bf.items(), key=lambda kv: -kv[1]):
            lines.append('  %-16s %-60s %-22s %6d' % (kk + (n,)))
        lines.append('')
        lines.append('per mnemonic (match / both_fault / lean_faults / emu_faults / mismatch):')
        for m in sorted(by_mn):
            v = by_mn[m]
            lines.append('  %-12s %6d %6d %6d %6d %6d' % (m, v['match'], v['both_fault'], v['lean_faults'],
                                                         v['emu_faults'], v['mismatch']))
        if mm_explained:
            report['backends'][e.name]['mismatch_explained'] = dict(mm_explained)
            lines.append('')
            lines.append('value mismatches by cause:')
            for rs, n in sorted(mm_explained.items(), key=lambda kv: -kv[1]):
                lines.append('  %6d  %s' % (n, rs))
        nred = 0
        lf = sorted(k for k in examples if k[0] == 'lean_faults')
        if lf:
            report['backends'][e.name]['lean_fault_reasons'] = dict(lf_reasons)
            lines.append('')
            lines.append('lean faults by reason (v2 raises an Exception, %s executes):' % e.name)
            for rs, n in sorted(lf_reasons.items(), key=lambda kv: -kv[1]):
                lines.append('  %6d  %s' % (n, rs))
            lines.append('')
            lines.append('lean faults, one example per mnemonic and reason:')
            for key in lf:
                c, l, r, d = examples[key]
                lines.append('  %-10s %08x %-40s %s' % (key[1], c.word, asm[c.word], l.status[:150]))
        for key in sorted(examples, key=lambda k: (k[0] != 'mismatch', k[0] != 'emu_faults', k)):
            c, l, r, d = examples[key]
            if key[0] == 'lean_faults':
                continue
            lines.append('')
            lines.append('### %s  %s  [%s]  e.g. %08x  %s' % (key[0], key[1], key[2], c.word, asm[c.word]))
            if key[0] in ('mismatch', 'emu_faults') and nred < args.reduce:
                c2 = reduce_case(c, lean, e, key[0])
                l2, r2 = lean.run([c2])[0], e.run([c2])[0]
                k2, d2 = compare(c2, l2, r2)
                nred += 1
                lines.append('minimal reproducer (%s):' % k2)
                lines.append(c2.describe())
                if k2 == 'mismatch':
                    lines += ['  ' + x for x in d2]
                else:
                    lines.append('  lean %s   %s %s' % (l2.status, e.name, r2.status))
                lines.append('  input line: ' + c2.line()[:120] + ' ...')
            else:
                lines.append(c.describe() if key[0] != 'lean_faults' else '  (state irrelevant)')
                if key[0] == 'mismatch':
                    lines += ['  ' + x for x in d[:12]]
                else:
                    lines.append('  lean %s   %s %s' % (l.status, e.name, r.status))
    # emulator-vs-emulator agreement
    if len(emus) == 2:
        a, b = emus
        dis = Counter()
        ex = {}
        for c, ra, rb in zip(cases, eres[a.name], eres[b.name]):
            if ra.ok != rb.ok:
                k = 'fault-differs'
            elif ra.ok:
                k, d = compare(c, ra, rb)
            else:
                k = 'both_fault'
            dis[k] += 1
            if k not in ('match', 'both_fault'):
                ex.setdefault((k, mnemonic(asm[c.word])), (c, ra, rb, d if k == 'mismatch' else []))
        report['emu_agreement'] = dict(dis)
        lines.append('')
        lines.append('## %s vs %s: %s' % (a.name, b.name, ', '.join('%s %d' % kv for kv in sorted(dis.items()))))
        for (k, mn), (c, ra, rb, dd) in sorted(ex.items()):
            lines.append('  %s %s e.g. %08x %s: %s %s / %s %s' % (k, mn, c.word, asm[c.word], a.name, ra.status,
                                                                 b.name, rb.status))
            if dd:
                lines.append('    ' + c.describe().split('\n')[0])
                lines += ['    (lean=%s, emu=%s) %s' % (a.name, b.name, x) for x in dd[:6]]
    lean.pipe.close()
    for e in emus:
        if hasattr(e, 'pipe'):
            e.pipe.close()
    text = '\n'.join(lines) + '\n'
    if args.out:
        with open(args.out, 'w') as f:
            f.write(text)
        with open(os.path.splitext(args.out)[0] + '.json', 'w') as f:
            json.dump(report, f, indent=1)
    print(text)
    print('done in %.0fs' % (time.time() - t0), file=sys.stderr)


def cmd_one(args):
    global BASE
    BASE = args.base
    rng = random.Random(args.seed)
    if args.pac == 'off':
        DeviceBackend.PAC_OFF = True
        if 'pauth' not in args.cpu:
            args.cpu += ',pauth=off'
    if 'device' in args.backends.split(','):
        # as `run` does: the device gets the current runner, and Lean the device's HWCAPs and MIDR_EL1
        DeviceBackend.push()
        h, h2, midr = DeviceBackend.info()
        lean = LeanBackend(args.ext, (h, h2), midr)
    else:
        lean = LeanBackend(args.ext, None, QemuBackend.info(args.cpu)[2])
    emus = make_backends(args.backends.split(','), args.cpu)
    asm = disasm([int(w, 16) for w in args.words])
    for i, w in enumerate(args.words):
        c = rand_state(rng, Case(i, int(w, 16)))
        l = lean.run([c])[0]
        print('%s  %s' % (w, asm[int(w, 16)]))
        for e in emus:
            r = e.run([c])[0]
            k, d = compare(c, l, r)
            print('  %s: %s (lean %s, %s %s)' % (e.name, k, l.status, e.name, r.status))
            if k == 'mismatch':
                for x in d:
                    print('    ' + x)


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--ext', default='empty')
    r.add_argument('--spec', help="'v1', comma-separated mask/value or words, or a file of them")
    r.add_argument('--space', choices=sorted(SPACES), help='sample this space, keep words the extension decodes')
    r.add_argument('--ext-only', action='store_true', help='with --spec: keep only words the extension decodes')
    r.add_argument('--base-only', action='store_true', help='with --spec: keep only words v1 decodes')
    r.add_argument('--mnemonics', help='with --space: keep only these mnemonics (llvm names, comma-separated)')
    r.add_argument('--vmode', choices=['mixed', 'fp'], default='mixed',
                   help="fp: each case uses one FP lane width for every V register, mostly special values")
    r.add_argument('-n', type=int, default=2000)
    r.add_argument('--seed', type=int, default=1)
    r.add_argument('--backends', default='qemu,unicorn')
    r.add_argument('--cpu', default='max')
    r.add_argument('--reduce', type=int, default=20, help='reduce at most this many examples per backend')
    r.add_argument('--pac', choices=['os', 'off'], default='os',
                   help="off: pointer-authentication keys disabled (qemu: pauth=off; device: PR_PAC_SET_ENABLED_KEYS), "
                        "the configuration v1 models (PAC hints are NOPs)")
    r.add_argument('--sp-misalign', type=float, default=0.0, help='base spaces: probability of a misaligned SP')
    r.add_argument('--pool', type=int, default=400000, help='base spaces: candidate words sampled before stratification')
    r.add_argument('--out')
    o = sub.add_parser('one')
    o.add_argument('--ext', default='empty')
    o.add_argument('--seed', type=int, default=1)
    o.add_argument('--backends', default='qemu,unicorn')
    o.add_argument('--cpu', default='max')
    o.add_argument('--pac', choices=['os', 'off'], default='os')
    o.add_argument('--base', action='store_true', help='base-ISA case generation (PC, edge values)')
    o.add_argument('words', nargs='+')
    args = ap.parse_args()
    {'run': cmd_run, 'one': cmd_one}[args.cmd](args)


if __name__ == '__main__':
    main()
