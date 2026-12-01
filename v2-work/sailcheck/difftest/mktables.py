#!/usr/bin/env python3
"""Print the RESULTS.md run tables from results/*.json and *.log."""
import json, os, re
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
def row(name):
    j = json.load(open(os.path.join(R, name + '.json')))
    log = open(os.path.join(R, name + '.log')).read()
    m = re.search(r'(\d+) forms in the sampled pool', log)
    forms = m.group(1) if m else '-'
    s = j['backends']['sail']['kinds']; q = j['backends']['qemu']['kinds']; e = j.get('emu_agreement', {})
    f = lambda k: '%d / %d / %d / %d / **%d**' % (k.get('match', 0), k.get('both_fault', 0), k.get('lean_faults', 0), k.get('emu_faults', 0), k.get('mismatch', 0))
    return '| %s | %d | %s | %d | %s | %s | %s |' % (name, j['n'], forms, len(j['backends']['sail']['by_mnemonic']), f(s), f(q),
        'match %d, both fault %d, fault differs %d, mismatch %d' % (e.get('match', 0), e.get('both_fault', 0), e.get('fault-differs', 0), e.get('mismatch', 0)))
print('| run | cases | forms | mnemonics | v2 vs Sail: match / both fault / v2 faults / Sail faults / mismatch | v2 vs qemu (same columns) | Sail vs qemu |')
print('|---|---|---|---|---|---|---|')
for n in sorted(f[:-5] for f in os.listdir(R) if f.endswith('.json')):
    try:
        print(row(n))
    except Exception as ex:
        print('| %s | (%s) |' % (n, ex))
