import re, random, sys
random.seed(12345)
src = open(sys.argv[1]).read()
dec = src[src.index('def decode (w : BitVec 32)'):src.index('def hexWord32')]
pairs = re.findall(r'\(w &&& 0x([0-9a-f]{8})#32\) == 0x([0-9a-f]{8})#32', dec)
words = set()
def bits_of(m): return [i for i in range(32) if not (m >> i) & 1]
for ms, vs in pairs:
    m, v = int(ms, 16), int(vs, 16)
    free = bits_of(m)
    ctrl = [b for b in free if b >= 10 and not (16 <= b <= 20)]
    reg = [b for b in free if b not in ctrl]
    base = v | (0x041 & ~m) | ((3 << 16) & ~m)
    if len(ctrl) <= 16:
        for k in range(1 << len(ctrl)):
            w = base
            for j, b in enumerate(ctrl):
                if (k >> j) & 1: w |= 1 << b
            words.add(w)
    else:
        for _ in range(65536):
            w = base
            for b in ctrl:
                if random.getrandbits(1): w |= 1 << b
            words.add(w)
    for _ in range(4096):
        w = v
        for b in free:
            if random.getrandbits(1): w |= 1 << b
        words.add(w)
# system register space: MRS/MSR every sysreg, Rt = 0
for L in (0, 1):
    for sr in range(1 << 15):
        words.add(0xd5000000 | (L << 21) | (1 << 20) | ((sr & 0x7fff) << 5) | 0)
# whole 0xd503xxxx hint/barrier/pstate space with Rt=31, and 0xd500xxxx MSR-imm
for x in range(1 << 12):
    words.add(0xd503201f | ((x & 0x7f) << 5)) if x < 128 else None
    words.add(0xd503301f | ((x & 0x7f) << 5)) if x < 128 else None
for op1 in range(8):
    for crm in range(16):
        for op2 in range(8):
            words.add(0xd500401f | (op1 << 16) | (crm << 8) | (op2 << 5))
# FP 1-source / FP<->int every opcode x ftype x sf x rmode with low regs
for sf in (0, 1):
    for ft in range(4):
        for rm in range(4):
            for op in range(8):
                words.add((sf << 31) | 0x1e200000 | (ft << 22) | (rm << 19) | (op << 16) | 0x41)
for ft in range(4):
    for op in range(64):
        words.add(0x1e204000 | (ft << 22) | (op << 15) | 0x41)
for w in sorted(words):
    print('%08x' % w)
