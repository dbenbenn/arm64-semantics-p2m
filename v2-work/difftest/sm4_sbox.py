#!/usr/bin/env python3
"""SM4E: drive every S-box entry through round 0 at every byte position, on qemu and Unicorn.

Round 0 of SM4E substitutes the bytes of X1 ^ X2 ^ X3 ^ rk0 (X = the 32-bit lanes of Vd, rk = lanes
of Vn), so choosing rk0 fixes those four S-box inputs. Case k sets all four input bytes to k
(256 cases), plus 256 more with the bytes k, k+1, k+2, k+3; and the same with Rd = Rn (aliasing),
where Vn = Vd, so X0 is chosen instead to make the inputs X1 ^ X2 ^ X3 ^ X0 hit k.
"""
import random
import difftest as d

rng = random.Random(11)
cases = []
for alias in (False, True):
    for mode in (0, 1):
        for k in range(256):
            want = sum(((k + (i if mode else 0)) & 255) << (8 * i) for i in range(4))
            c = d.rand_state(rng, d.Case(len(cases), 0xcec08400 if alias else 0xcec08420))
            x = [(c.v[0] >> (32 * j)) & 0xffffffff for j in range(4)]
            if alias:
                x[0] = x[1] ^ x[2] ^ x[3] ^ want
                c.v[0] = sum(x[j] << (32 * j) for j in range(4))
            else:
                rk = [(c.v[1] >> (32 * j)) & 0xffffffff for j in range(4)]
                rk[0] = x[1] ^ x[2] ^ x[3] ^ want
                c.v[1] = sum(rk[j] << (32 * j) for j in range(4))
            cases.append(c)
lean = d.LeanBackend('cryptoSm')
lr = lean.run(cases)
for B in (d.QemuBackend(), d.UnicornBackend()):
    er = B.run(cases)
    kinds = {}
    for c, l, e in zip(cases, lr, er):
        k, det = d.compare(c, l, e)
        kinds[k] = kinds.get(k, 0) + 1
        if k != 'match' and kinds[k] <= 3:
            print(B.name, k, '%08x' % c.word, det)
    print('SM4E S-box sweep (%d cases, all 256 entries x 4 byte positions, with and without Rd = Rn) vs %s: %s'
          % (len(cases), B.name, kinds))
