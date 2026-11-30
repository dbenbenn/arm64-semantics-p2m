#!/usr/bin/env python3
"""Disassemble the executable sections of AArch64 ELF files with llvm-objdump and write, per distinct
instruction word, `hexword<TAB>mnemonic<TAB>example-operands<TAB>count<TAB>libs`. Words llvm-objdump does not
recognise as instructions (<unknown>, .word: literal pools, padding) are skipped."""
import subprocess, sys, re, collections
OBJDUMP = '/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin/llvm-objdump'
import os
base = sys.argv[3] if len(sys.argv) > 3 else '.'
libs = [os.path.join(base, l.strip()) for l in open(sys.argv[1]) if l.strip()]
out = sys.argv[2]
cnt = collections.Counter(); mn = {}; where = collections.defaultdict(set)
pat = re.compile(r'^\s*[0-9a-f]+:\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$')
for lib in libs:
    p = subprocess.run([OBJDUMP, '-d', '--triple=aarch64', '--mattr=+all', lib], capture_output=True, text=True)
    name = lib.rsplit('/', 1)[-1]
    for line in p.stdout.splitlines():
        m = pat.match(line)
        if not m: continue
        w, op, args = m.groups()
        if op.startswith('<unknown>') or op.startswith('.'): continue
        cnt[w] += 1; where[w].add(name)
        if w not in mn: mn[w] = (op, args.split('//')[0].strip())
with open(out, 'w') as f:
    for w, c in cnt.items():
        f.write('%s\t%s\t%s\t%d\t%s\n' % (w, mn[w][0], mn[w][1], c, ','.join(sorted(where[w]))))
print(len(cnt), 'distinct words,', sum(cnt.values()), 'instructions')
