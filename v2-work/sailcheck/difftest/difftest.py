#!/usr/bin/env python3
"""Differential tester for Arm64 semantics v2: one instruction, Lean vs qemu-user vs Unicorn.

See README.md in this directory. Quick use:

    python3 difftest.py run --ext empty --spec v1 -n 3000
    python3 difftest.py run --ext simdScalar --space simd -n 20000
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
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))   # read-only use: diffstep and the qemu runner
LEAN_EXE = os.path.join(REPO, '.lake', 'build', 'bin', 'diffstep')
RUNNER = os.path.join(REPO, 'v2-work', 'difftest', 'qemu', 'runner')
SPECDIR = os.path.abspath(os.path.join(HERE, '..'))
SAILSTEP = os.path.join(SPECDIR, 'runner', 'target', 'release', 'sailstep')
SAIL_IR = os.path.join(SPECDIR, 'dl', 'ir', 'armv9p4-v128.ir')   # tools/patch_ir.py
SAIL_CFG = os.path.join(SPECDIR, 'isla-cfg', 'armv9p4.toml')
SAIL_THREADS = int(os.environ.get('SAIL_THREADS', '20'))
QEMU = '/nix/store/72yvgbzqvh99gd35nclwckvbgr7fcb8j-qemu-user-10.2.4/bin/qemu-aarch64'
UNICORN_PATH = '/nix/store/v5m56nazq2zlh96bm7hcig6g9gnvwjqd-python3.13-unicorn-2.1.4/lib/python3.13/site-packages'
LLVM_MC = '/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin/llvm-mc'

TRAMP = 0x300000000
PC = TRAMP + 0x800          # where the runner puts the test word (tramp_testword)
MEMBASE = 0x7e0000000       # two pages; the window straddles the page boundary
WOFF = 0x1000 - 256
WLEN = 512
FPSR_MASK = 0x0800009f
M64 = (1 << 64) - 1


# ----------------------------------------------------------------------------- cases

class Case:
    __slots__ = ('id', 'word', 'pc', 'x', 'sp', 'nzcv', 'fpsr', 'v', 'perms', 'win')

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

    def line(self):
        f = [str(self.id), '%08x' % self.word, '%016x' % self.pc]
        f += ['%016x' % r for r in self.x]
        f += ['%016x' % self.sp, '%x' % self.nzcv, '%08x' % self.fpsr]
        f += ['%032x' % r for r in self.v]
        f += ['%x' % MEMBASE, self.perms, '%x' % WOFF, self.win.hex()]
        return ' '.join(f)

    def copy(self, id=None):
        c = Case(self.id if id is None else id, self.word)
        c.pc, c.x, c.sp, c.nzcv, c.fpsr = self.pc, list(self.x), self.sp, self.nzcv, self.fpsr
        c.v, c.perms, c.win = list(self.v), self.perms, self.win
        return c

    def describe(self):
        out = ['word %08x  pc %x  sp %x  nzcv %x  fpsr %08x  pages %s (base %x)' %
               (self.word, self.pc, self.sp, self.nzcv, self.fpsr, self.perms, MEMBASE)]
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
    __slots__ = ('id', 'status', 'pc', 'x', 'sp', 'nzcv', 'fpsr', 'v', 'mem', 'raw')

    @staticmethod
    def parse(line):
        f = line.split()
        r = Result()
        r.raw = line
        r.id = f[0]
        r.status = f[1]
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

    def __init__(self, ext, hwcap=None):
        self.pipe = Pipe([LEAN_EXE, ext] + (['--hwcap', '%x' % hwcap[0], '%x' % hwcap[1]] if hwcap else []))

    def run(self, cases):
        return [Result.parse(l) for l in self.pipe.run([c.line() for c in cases])]


class QemuBackend:
    name = 'qemu'

    def __init__(self, cpu='max'):
        self.cpu = cpu
        self.pipe = Pipe([QEMU, '-cpu', cpu, RUNNER])

    def run(self, cases):
        return [Result.parse(l) for l in self.pipe.run([c.line() for c in cases])]


class DeviceBackend:
    """The same runner, natively on a real AArch64 Linux/Android device over adb (ADB_SERIAL selects the
    device; ADB overrides the adb binary). The runner is static, so it needs no libc on the device."""
    name = 'device'
    PATH = '/data/local/tmp/difftest-runner'

    @staticmethod
    def adb():
        a = [os.environ.get('ADB', 'adb')]
        return a + (['-s', os.environ['ADB_SERIAL']] if os.environ.get('ADB_SERIAL') else [])

    @classmethod
    def push(cls):
        subprocess.run(cls.adb() + ['push', RUNNER, cls.PATH], check=True, capture_output=True)
        subprocess.run(cls.adb() + ['shell', 'chmod', '755', cls.PATH], check=True)

    @classmethod
    def hwcap(cls):
        h, h2 = subprocess.run(cls.adb() + ['shell', cls.PATH, '--hwcap'], capture_output=True,
                               text=True, check=True).stdout.split()
        return int(h, 16), int(h2, 16)

    def __init__(self):
        self.pipe = Pipe(self.adb() + ['shell', '-T', self.PATH])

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


class UnicornBackend:
    name = 'unicorn'

    def __init__(self):
        sys.path.insert(0, UNICORN_PATH)
        import unicorn
        from unicorn import arm64_const as A
        self.U, self.A = unicorn, A
        self.uc = unicorn.Uc(unicorn.UC_ARCH_ARM64, unicorn.UC_MODE_ARM)
        self.uc.ctl_set_cpu_model(A.UC_CPU_ARM64_MAX)
        self.code_page = PC & ~0xfff
        self.uc.mem_map(self.code_page, 0x1000, unicorn.UC_PROT_READ | unicorn.UC_PROT_EXEC)
        self.uc.reg_write(A.UC_ARM64_REG_CPACR_EL1, 3 << 20)
        self.X = [getattr(A, 'UC_ARM64_REG_X%d' % i) for i in range(29)] + [A.UC_ARM64_REG_X29, A.UC_ARM64_REG_X30]
        self.Q = [getattr(A, 'UC_ARM64_REG_Q%d' % i) for i in range(32)]

    def run(self, cases):
        return [self.run1(c) for c in cases]

    def run1(self, c):
        U, A, uc = self.U, self.A, self.uc
        prot = {'w': U.UC_PROT_READ | U.UC_PROT_WRITE, 'r': U.UC_PROT_READ, 'n': U.UC_PROT_NONE}
        uc.mem_write(PC, c.word.to_bytes(4, 'little'))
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
        status = 'ok'
        try:
            uc.emu_start(PC, PC + 4, count=1)
        except U.UcError as e:
            status = 'uc:' + str(e).replace(' ', '_')
        r = Result()
        r.id = str(c.id)
        r.status = status
        r.pc = uc.reg_read(A.UC_ARM64_REG_PC)
        r.x = [uc.reg_read(self.X[i]) for i in range(31)]
        r.sp = uc.reg_read(A.UC_ARM64_REG_SP)
        r.nzcv = (uc.reg_read(A.UC_ARM64_REG_NZCV) >> 28) & 15
        r.fpsr = uc.reg_read(A.UC_ARM64_REG_FPSR)
        r.v = [uc.reg_read(self.Q[i]) for i in range(32)]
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
    for side in (lean, emu):
        if d and getattr(side, 'raw', None) and ' clamp=' in side.raw:
            d.append('note: Sail used an integer beyond +-2^126 (Isla i128 limit), result may be unreliable')
    return ('mismatch' if d else 'match'), d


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
    global VMODE
    VMODE = args.vmode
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
    if 'device' in args.backends.split(','):
        # a real CPU: push the runner, and gate v2 with the device's own AT_HWCAP bits
        DeviceBackend.push()
        hw = DeviceBackend.hwcap()
        print('device: HWCAP %x HWCAP2 %x' % hw, file=sys.stderr)
    elif args.cpu != 'max':
        # gate v2 like the emulated CPU: Lean runs on a Cpu with the model's AT_HWCAP bits
        h, h2 = subprocess.run([QEMU, '-cpu', args.cpu, RUNNER, '--hwcap'], capture_output=True,
                               text=True).stdout.split()
        hw = (int(h, 16), int(h2, 16))
        print('cpu %s: HWCAP %x HWCAP2 %x' % (args.cpu, hw[0], hw[1]), file=sys.stderr)
    lean = LeanBackend(args.ext, hw)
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

    report = {'ext': args.ext, 'n': len(cases), 'seed': args.seed, 'cpu': args.cpu, 'backends': {},
              'spec': args.spec or args.space}
    lines = []
    lines.append('# difftest run: ext=%s cases=%d seed=%d spec=%s backends=%s cpu=%s' %
                 (args.ext, len(cases), args.seed, args.spec or args.space, args.backends, args.cpu))
    for e in emus:
        kinds = Counter()
        bf = Counter()
        by_mn = defaultdict(Counter)
        examples = {}
        for c, l, r in zip(cases, lres, eres[e.name]):
            k, d = compare(c, l, r)
            kinds[k] += 1
            mn = mnemonic(asm[c.word])
            key = (k, mn, fields_of(k, d) if k == 'mismatch' else ('' if k == 'lean_faults' else r.status.split(':')[0] if k == 'emu_faults' else ''))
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
        nred = 0
        lf = sorted(k for k in examples if k[0] == 'lean_faults')
        if lf:
            lines.append('')
            lines.append('lean faults (v2 raises an Exception, %s executes), one example per mnemonic:' % e.name)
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
                ex.setdefault((k, mnemonic(asm[c.word])), (c, ra, rb))
        report['emu_agreement'] = dict(dis)
        lines.append('')
        lines.append('## %s vs %s: %s' % (a.name, b.name, ', '.join('%s %d' % kv for kv in sorted(dis.items()))))
        for (k, mn), (c, ra, rb) in sorted(ex.items()):
            lines.append('  %s %s e.g. %08x %s: %s %s / %s %s' % (k, mn, c.word, asm[c.word], a.name, ra.status,
                                                                 b.name, rb.status))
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
    rng = random.Random(args.seed)
    lean = LeanBackend(args.ext)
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
    r.add_argument('--out')
    o = sub.add_parser('one')
    o.add_argument('--ext', default='empty')
    o.add_argument('--seed', type=int, default=1)
    o.add_argument('--backends', default='qemu,unicorn')
    o.add_argument('--cpu', default='max')
    o.add_argument('words', nargs='+')
    args = ap.parse_args()
    {'run': cmd_run, 'one': cmd_one}[args.cmd](args)


if __name__ == '__main__':
    main()
