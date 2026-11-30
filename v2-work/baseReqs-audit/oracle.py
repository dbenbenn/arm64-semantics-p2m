import sys, os
S = sys.argv[1]
full = open(S + '/full.txt').read().split('\n')
feats = [l.strip() for l in open(S + '/feats.txt') if l.strip()]
need = [[] for _ in full]
for f in feats:
    d = open(S + '/drop/' + f + '.txt').read().split('\n')
    assert len(d) == len(full), f
    for i, (a, b) in enumerate(zip(full, d)):
        if a != b:
            need[i].append(f if b.startswith('<unknown>') else f + '~')  # ~ = text changed, not rejected
lean = open(S + '/all.lean.tsv').read().split('\n')
with open(S + '/oracle.tsv', 'w') as out:
    for i, l in enumerate(lean):
        if not l: continue
        out.write(l + '\t' + full[i] + '\t' + (','.join(need[i]) or '-') + '\n')
