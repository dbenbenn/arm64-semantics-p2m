#!/usr/bin/env python3
"""Feature-gating check: which words SIGILL on which qemu CPU model, against AT_HWCAP and v2.

For every QEMU CPU model: read AT_HWCAP/AT_HWCAP2 inside the guest, run one representative word
per feature, and check (1) qemu raises SIGILL exactly when the model's HWCAP lacks the feature,
(2) v2 (`diffstep <ext> --hwcap H H2`, i.e. `execDecoded` on a CPU with the model's bits) raises
SIGILL exactly when qemu does (for words v2 decodes).

    python3 gating.py [--ext empty] [--out results/gating.md]
"""
import argparse
import random
import subprocess
import sys

import difftest as d

HWCAP = {0: 'FP', 1: 'ASIMD', 2: 'EVTSTRM', 3: 'AES', 4: 'PMULL', 5: 'SHA1', 6: 'SHA2', 7: 'CRC32',
         8: 'ATOMICS', 9: 'FPHP', 10: 'ASIMDHP', 11: 'CPUID', 12: 'ASIMDRDM', 13: 'JSCVT', 14: 'FCMA',
         15: 'LRCPC', 16: 'DCPOP', 17: 'SHA3', 18: 'SM3', 19: 'SM4', 20: 'ASIMDDP', 21: 'SHA512',
         22: 'SVE', 23: 'ASIMDFHM', 24: 'DIT', 25: 'USCAT', 26: 'ILRCPC', 27: 'FLAGM', 28: 'SSBS',
         29: 'SB', 30: 'PACA', 31: 'PACG', 32: 'GCS', 33: 'CMPBR', 34: 'FPRCVT', 35: 'F8MM8',
         36: 'F8MM4', 37: 'SVE_F16MM', 38: 'SVE_ELTPERM', 39: 'SVE_AES2', 40: 'SVE_BFSCALE',
         41: 'SVE2P2', 42: 'SME2P2', 43: 'SME_SBITP2', 44: 'SME_AES', 45: 'SME_SFEXPA', 46: 'SME_STMOP',
         47: 'SME_SMOP4'}
HWCAP2 = {0: 'DCPODP', 1: 'SVE2', 2: 'SVEAES', 3: 'SVEPMULL', 4: 'SVEBITPERM', 5: 'SVESHA3',
          6: 'SVESM4', 7: 'FLAGM2', 8: 'FRINT', 9: 'SVEI8MM', 10: 'SVEF32MM', 11: 'SVEF64MM',
          12: 'SVEBF16', 13: 'I8MM', 14: 'BF16', 15: 'DGH', 16: 'RNG', 17: 'BTI', 18: 'MTE', 19: 'ECV',
          20: 'AFP', 21: 'RPRES', 22: 'MTE3', 23: 'SME', 24: 'SME_I16I64', 25: 'SME_F64F64',
          26: 'SME_I8I32', 27: 'SME_F16F32', 28: 'SME_B16F32', 29: 'SME_F32F32', 30: 'SME_FA64',
          31: 'WFXT', 32: 'EBF16', 33: 'SVE_EBF16', 34: 'CSSC', 35: 'RPRFM', 36: 'SVE2P1', 37: 'SME2',
          38: 'SME2P1', 39: 'SME_I16I32', 40: 'SME_BI32I32', 41: 'SME_B16B16', 42: 'SME_F16F16',
          43: 'MOPS', 44: 'HBC', 45: 'SVE_B16B16', 46: 'LRCPC3', 47: 'LSE128', 48: 'FPMR',
          49: 'LUT', 50: 'FAMINMAX', 51: 'F8CVT', 52: 'F8FMA', 53: 'F8DP4', 54: 'F8DP2', 55: 'F8E4M3',
          56: 'F8E5M2', 57: 'SME_LUTV2', 58: 'SME_F8F16', 59: 'SME_F8F32', 60: 'SME_SF8FMA',
          61: 'SME_SF8DP4', 62: 'SME_SF8DP2', 63: 'POE'}

# (feature needed: ('hwcap'|'hwcap2', bit) or None, word, assembly). x2 points into the rw page.
WORDS = [
    (None, 0x0e22e020, 'pmull v0.8h, v1.8b, v2.8b (base AdvSIMD)'),
    (('hwcap', 3), 0x4e284820, 'aese v0.16b, v1.16b'),
    (('hwcap', 3), 0x4e286820, 'aesmc v0.16b, v1.16b'),
    (('hwcap', 4), 0x0ee2e020, 'pmull v0.1q, v1.1d, v2.1d'),
    (('hwcap', 5), 0x5e280820, 'sha1h s0, s1'),
    (('hwcap', 5), 0x5e020020, 'sha1c q0, s1, v2.4s'),
    (('hwcap', 6), 0x5e024020, 'sha256h q0, q1, v2.4s'),
    (('hwcap', 6), 0x5e282820, 'sha256su0 v0.4s, v1.4s'),
    (('hwcap', 7), 0x1ac24020, 'crc32b w0, w1, w2'),
    (('hwcap', 7), 0x9ac25c20, 'crc32cx w0, w1, x2'),
    (('hwcap', 8), 0xf8200041, 'ldadd x0, x1, [x2]'),
    (('hwcap', 8), 0xc8a07c41, 'cas x0, x1, [x2]'),
    (('hwcap', 8), 0xf8208041, 'swp x0, x1, [x2]'),
    (('hwcap', 9), 0x1ee22820, 'fadd h0, h1, h2'),
    (('hwcap', 10), 0x4e421420, 'fadd v0.8h, v1.8h, v2.8h'),
    (('hwcap', 12), 0x6e828420, 'sqrdmlah v0.4s, v1.4s, v2.4s'),
    (('hwcap', 10), 0x4f029020, 'fmul v0.8h, v1.8h, v2.h[0] (v2 simdElem)'),
    (('hwcap', 10), 0x5f029020, 'fmul h0, h1, v2.h[0] (v2 simdElem)'),
    (('hwcap', 12), 0x6f82d020, 'sqrdmlah v0.4s, v1.4s, v2.s[0] (v2 simdElem)'),
    (('hwcap', 20), 0x4f82e020, 'sdot v0.4s, v1.16b, v2.4b[0] (v2 simdElem)'),
    (None, 0x0d600040, 'ld2 { v0.b, v1.b }[0], [x2] (v2 simdLane)'),
    (('hwcap', 13), 0x1e7e0020, 'fjcvtzs w0, d1'),
    (('hwcap', 14), 0x6e82c420, 'fcmla v0.4s, v1.4s, v2.4s, #0'),
    (('hwcap', 15), 0xf8bfc040, 'ldapr x0, [x2]'),
    (('hwcap', 17), 0xce020420, 'eor3 v0.16b, v1.16b, v2.16b, v1.16b'),
    (('hwcap', 17), 0xce220420, 'bcax v0.16b, v1.16b, v2.16b, v1.16b'),
    (('hwcap', 17), 0xce628c20, 'rax1 v0.2d, v1.2d, v2.2d'),
    (('hwcap', 17), 0xce820420, 'xar v0.2d, v1.2d, v2.2d, #1'),
    (('hwcap', 18), 0xce420c20, 'sm3ss1 v0.4s, v1.4s, v2.4s, v3.4s'),
    (('hwcap', 18), 0xce428020, 'sm3tt1a v0.4s, v1.4s, v2.s[0]'),
    (('hwcap', 18), 0xce62c020, 'sm3partw1 v0.4s, v1.4s, v2.4s'),
    (('hwcap', 19), 0xcec08420, 'sm4e v0.4s, v1.4s'),
    (('hwcap', 19), 0xce62c820, 'sm4ekey v0.4s, v1.4s, v2.4s'),
    (('hwcap', 20), 0x4e829420, 'sdot v0.4s, v1.16b, v2.16b'),
    (('hwcap', 21), 0xce628020, 'sha512h q0, q1, v2.2d'),
    (('hwcap', 21), 0xcec08020, 'sha512su0 v0.2d, v1.2d'),
    (('hwcap', 23), 0x0e22ec20, 'fmlal v0.2s, v1.2h, v2.2h'),
    (('hwcap', 26), 0x99400040, 'ldapur x0, [x2]'),
    (('hwcap', 27), 0xd500401f, 'cfinv'),
    (('hwcap', 29), 0xd50330ff, 'sb'),
    (('hwcap2', 8), 0x2e21e820, 'frint32x v0.2s, v1.2s'),
    (('hwcap2', 13), 0x4e82a420, 'smmla v0.4s, v1.16b, v2.16b'),
    (('hwcap2', 14), 0x2e42fc20, 'bfdot v0.2s, v1.4h, v2.4h'),
    (('hwcap2', 34), 0xdac02020, 'abs x0, x1 (CSSC)'),
]


def names(h, table):
    return [table.get(i, 'bit%d' % i) for i in range(64) if (h >> i) & 1]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--ext', default='empty')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    models = [l.split()[0] for l in subprocess.run([d.QEMU, '-cpu', 'help'], capture_output=True,
                                                    text=True).stdout.splitlines()[1:] if l.strip()]
    caps = {}
    for m in models:
        h, h2 = subprocess.run([d.QEMU, '-cpu', m, d.RUNNER, '--hwcap'], capture_output=True,
                               text=True).stdout.split()
        caps[m] = (int(h, 16), int(h2, 16))
    rng = random.Random(7)
    cases = []
    for i, (feat, w, a) in enumerate(WORDS):
        c = d.rand_state(rng, d.Case(i, w))
        c.perms = 'ww'
        c.x[2] = (d.MEMBASE + 0x1000) & ~15
        cases.append(c)
    dec = d.lean_decode_filter(args.ext, [w for _, w, _ in WORDS])
    out = ['# Feature gating: qemu-user 10.2.4 CPU models vs AT_HWCAP vs v2', '']
    out.append('## AT_HWCAP / AT_HWCAP2 per model (read in the guest with getauxval)')
    out.append('')
    for m in models:
        h, h2 = caps[m]
        out.append('- **%s**: HWCAP %016x HWCAP2 %016x' % (m, h, h2))
        out.append('  - HWCAP: ' + ' '.join(names(h, HWCAP)))
        out.append('  - HWCAP2: ' + (' '.join(names(h2, HWCAP2)) or '(none)'))
    out.append('')
    out.append('## SIGILL per word and model')
    out.append('')
    out.append('Cell: `ILL` = qemu raised SIGILL, `ok` = executed (or another signal: shown). '
               '`!` marks a disagreement with the HWCAP bit (expected SIGILL iff the bit is clear). '
               'After `/`: v2 on a CPU with that model\'s HWCAP bits (`ILL` = `sigill`, `ok` = executed, '
               '`exc` = another Exception, i.e. v2 fails closed, `-` = v2 does not decode the word); `!` = v2 executes where qemu raises SIGILL or the reverse.')
    out.append('')
    out.append('| word | instruction | needs | ' + ' | '.join(models) + ' |')
    out.append('|---|---|---|' + '---|' * len(models))
    problems = []
    failclosed = set()
    cells = {i: [] for i in range(len(WORDS))}
    for m in models:
        q = d.QemuBackend(m)
        h, h2 = caps[m]
        lean = d.Pipe([d.LEAN_EXE, args.ext, '--hwcap', '%x' % h, '%x' % h2])
        qr = q.run(cases)
        lr = [d.Result.parse(l) for l in lean.run([c.line() for c in cases])]
        q.pipe.close()
        lean.close()
        for i, (feat, w, a) in enumerate(WORDS):
            has = True if feat is None else bool((caps[m][0 if feat[0] == 'hwcap' else 1] >> feat[1]) & 1)
            st = qr[i].status
            ill = st.startswith('sig:4:')
            cell = 'ILL' if ill else ('ok' if st == 'ok' else d.short_emu(st))
            if ill == has:
                cell += '!'
                problems.append('%s: %s (%08x) qemu %s but HWCAP %s' % (m, a, w, cell, 'has it' if has else 'lacks it'))
            ls = lr[i].status
            if dec[w] == '0':
                lc = '-'
            else:
                lill = ls.startswith('exc:SIGILL')
                lc = 'ILL' if lill else ('ok' if ls == 'ok' else 'exc')
                if (ls == 'ok' and ill) or (lill and not ill):
                    # v2 executes what the CPU rejects (missing reqs), or raises SIGILL where the CPU
                    # executes (over-cautious reqs). An `exc` (fail-closed Exception) is never flagged.
                    lc += '!'
                    problems.append('%s: %s (%08x) v2 %s, qemu %s' % (m, a, w, ls[:80], st))
                elif lc == 'exc':
                    failclosed.add('%08x %s: v2 %s' % (w, a, ls[:110]))
            cells[i].append(cell + '/' + lc)
    for i, (feat, w, a) in enumerate(WORDS):
        need = '-' if feat is None else (HWCAP if feat[0] == 'hwcap' else HWCAP2)[feat[1]]
        out.append('| %08x | %s | %s | %s |' % (w, a, need, ' | '.join(cells[i])))
    out.append('')
    out.append('## Disagreements')
    out.append('')
    out += ['- ' + p for p in problems] or ['None.']
    out.append('')
    out.append('## v2 decodes but fails closed (Exception on every CPU; qemu SIGILLs or executes per HWCAP)')
    out.append('')
    out += ['- ' + p for p in sorted(failclosed)] or ['None.']
    text = '\n'.join(out) + '\n'
    if args.out:
        open(args.out, 'w').write(text)
    print(text)


if __name__ == '__main__':
    main()
