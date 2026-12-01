#!/usr/bin/env python3
"""Compare Sail and qemu directly (no Lean) on random states for given words; reduce one mismatch.
usage: cmp2.py [--vmode fp] [-n N] WORD..."""
import random, sys
import difftest as d
args = sys.argv[1:]
n = 50
if '--vmode' in args:
    i = args.index('--vmode'); d.VMODE = args[i + 1]; del args[i:i + 2]
if '-n' in args:
    i = args.index('-n'); n = int(args[i + 1]); del args[i:i + 2]
rng = random.Random(7)
S, Q = d.SailBackend(), d.QemuBackend()
asm = d.disasm([int(w, 16) for w in args])
for w in args:
    cs = [d.rand_state(rng, d.Case(i, int(w, 16))) for i in range(n)]
    rs, rq = S.run(cs), Q.run(cs)
    kinds = {}
    ex = None
    for c, a, b in zip(cs, rs, rq):
        k, det = d.compare(c, a, b)
        kinds[k] = kinds.get(k, 0) + 1
        if k == 'mismatch' and ex is None:
            ex = c
    print('%s %s: %s' % (w, asm[int(w, 16)], kinds))
    if ex is not None:
        c2 = d.reduce_case(ex, S, Q, 'mismatch')
        k, det = d.compare(c2, S.run([c2])[0], Q.run([c2])[0])
        print(c2.describe()); print('  (lean=sail, emu=qemu)'); [print('  ' + x) for x in det]
