#!/usr/bin/env python3
"""Print the run tables of RESULTS-base.md from the base-* reports' .json files.
usage: mktables_base.py [RESULTS_DIR ...]   (default: results/ and ../sailcheck/difftest/results/)"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
dirs = sys.argv[1:] or [os.path.join(HERE, 'results'), os.path.join(HERE, '..', 'sailcheck', 'difftest', 'results')]


def cols(k):
    return '%d / %d / %d / %d / **%d**' % (k.get('match', 0), k.get('both_fault', 0), k.get('lean_faults', 0),
                                           k.get('emu_faults', 0), k.get('mismatch', 0))


for d in dirs:
    names = sorted(f[:-5] for f in os.listdir(d) if f.endswith('.json') and '-base-' in '-' + f and
                   (f.startswith('base-') or '-base-' in f))
    if not names:
        continue
    print('\n%s\n' % os.path.relpath(d, HERE))
    j0 = json.load(open(os.path.join(d, names[0] + '.json')))
    bnames = list(j0['backends'])
    print('| run | cpu | cases | forms | mnemonics | ' + ' | '.join(
        'v1 vs %s: match / both fault / v1 faults / %s faults / mismatch' % (b, b) for b in bnames) + ' | %s vs %s |' % tuple(bnames[:2]) if len(bnames) > 1 else '|')
    print('|---' * (5 + len(bnames) + (1 if len(bnames) > 1 else 0)) + '|')
    for n in names:
        j = json.load(open(os.path.join(d, n + '.json')))
        row = ['%s' % n, j['cpu'], '%d' % j['n'], '%s' % j.get('forms', '-'), '%s' % j.get('mnemonics', '-')]
        for b in bnames:
            row.append(cols(j['backends'].get(b, {}).get('kinds', {})))
        if len(bnames) > 1:
            e = j.get('emu_agreement', {})
            row.append('match %d, both fault %d, fault differs %d, mismatch %d' % (
                e.get('match', 0), e.get('both_fault', 0), e.get('fault-differs', 0), e.get('mismatch', 0)))
        print('| ' + ' | '.join(row) + ' |')
    print()
    for n in names:
        j = json.load(open(os.path.join(d, n + '.json')))
        for b in bnames:
            m = j['backends'].get(b, {}).get('mismatch_explained')
            if m:
                print('%s, %s mismatches: %s' % (n, b, '; '.join('%d %s' % (v, k) for k, v in sorted(m.items(), key=lambda kv: -kv[1]))))
