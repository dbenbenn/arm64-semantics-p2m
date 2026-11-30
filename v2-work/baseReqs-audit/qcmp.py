import sys, struct, collections, glob, os
S = sys.argv[1]; reqcol = int(sys.argv[2]) if len(sys.argv) > 2 else 2
leanfile = sys.argv[3] if len(sys.argv) > 3 else S + '/oracle.tsv'
BITS = {}
for l in open(os.path.expanduser('~/claude/arm64-semantics-p2m/Definitions/Def_Arm64V2_Cpu.lean')):
    l = l.strip()
    if l.startswith('def ') and ': HwcapBit := ⟨' in l:
        name = l.split()[1]; rest = l.split('⟨')[1].rstrip('⟩')
        word, bit = [x.strip() for x in rest.split(',')]
        BITS[name] = (0 if word == '.hwcap' else 1, int(bit))
BITS.update({'FPRCVT': (0, 34), 'FAMINMAX': (1, 50), 'F8CVT': (1, 51)})
words = [l.strip() for l in open(S + '/qemu/words.txt')]
info = {}
for l in open(leanfile):
    p = l.rstrip('\n').split('\t')
    info[p[0]] = p
cpus = {}
for f in sorted(glob.glob(S + '/qemu/out.*')):
    b = open(f, 'rb').read()
    hw, hw2 = struct.unpack('<QQ', b[:16])
    cpus[f.split('out.')[1]] = (hw, hw2, b[16:])
def has(c, r):
    w, bit = BITS[r]; return (c[w] >> bit) & 1
res = collections.defaultdict(list)
for i, w in enumerate(words):
    p = info[w]
    reqs = [] if p[reqcol] == '-' else p[reqcol].split(',')
    ex = 'EXEC' if not any(k in p[3] for k in ('unsupported', 'unmodeled', 'not modeled')) else 'rejected'
    for name, (hw, hw2, out) in cpus.items():
        pred_ok = all(has((hw, hw2), r) for r in reqs)
        obs_ill = out[i:i+1] == b'I'
        if pred_ok and obs_ill:
            kind = 'UNDER'
        elif not pred_ok and not obs_ill:
            kind = 'OVER'
        else:
            continue
        missing = [r for r in reqs if not has((hw, hw2), r)]
        ctor = p[4].split(' ')[0].replace('Arm64.Instr.', '')
        mn = p[5].split(' ')[0] if len(p) > 5 else '?'
        res[(ex, kind, ctor, mn, ','.join(missing))].append((name, w + ' ' + (p[5] if len(p) > 5 else '')))
for k in sorted(res):
    v = res[k]
    cs = sorted(set(n for n, _ in v))
    ex = []
    for n, e in v:
        if e not in ex: ex.append(e)
    print('\t'.join(k), len(set(e for _, e in v)), ','.join(cs), ' | '.join(ex[:3]), sep='\t')
