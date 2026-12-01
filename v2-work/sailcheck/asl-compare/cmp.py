#!/usr/bin/env python3
"""cmp.py STEM...  : print old Sail decode_STEM_* + called execute_* fns, then new ASL (asl.py insn)."""
import re, sys, subprocess, os
S = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'dl', 'src', 'sail-arm', 'arm-v9.4-a', 'src', '')
src = open(S + 'instrs64.sail', encoding='latin-1').read().split('\n')
# index function bodies: start 'function NAME' to next line that is '}' at col 0
funcs = {}
i = 0
while i < len(src):
    m = re.match(r'function (?:clause )?(\w+)', src[i])
    if m and not src[i].startswith('function clause'):
        j = i
        while src[j] != '}' and not (j > i and src[j].endswith('}') and src[j].startswith('function')):
            j += 1
            if src[i].rstrip().endswith('}') and j == i + 1: j = i; break
        funcs.setdefault(m.group(1), []).append((i + 1, '\n'.join(src[i:j + 1])))
        i = j + 1
    else:
        i += 1
for stem in sys.argv[1:]:
    exs = []
    for name in sorted(funcs):
        if name.startswith('decode_' + stem + '_aarch64'):
            for ln, body in funcs[name]:
                print('### OLD instrs64.sail:%d %s' % (ln, name)); print(body); print()
                for e in re.findall(r'(execute_aarch64_\w+)\(', body):
                    if e not in exs: exs.append(e)
    for e in exs:
        for ln, body in funcs.get(e, []):
            print('### OLD instrs64.sail:%d %s' % (ln, e)); print(body); print()
    print('##### NEW'); sys.stdout.flush()
    subprocess.run(['python3', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools', 'asl.py'), 'insn', stem])
