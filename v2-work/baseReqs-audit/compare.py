import sys, collections
S = sys.argv[1]
PARENT = {'sha3': ['sha2'], 'fp16fml': ['fullfp16'], 'rcpc-immo': ['rcpc']}
def mapf(f, mnem, ops):
    vec = '.' in ops and any(t in ops for t in ('.8h', '.4h', '.2s', '.4s', '.2d', '.8b', '.16b', '.1d', '.1q', '.h', '.s', '.d', '.b'))
    if f == 'fp-armv8': return ['FP']
    if f == 'neon': return ['ASIMD']
    if f == 'aes': return ['PMULL'] if mnem.startswith('pmull') else ['AES']
    if f == 'sha2': return ['SHA1'] if mnem.startswith('sha1') else ['SHA2']
    if f == 'sha3': return ['SHA512'] if mnem.startswith('sha512') else ['SHA3']
    if f == 'fullfp16': return ['ASIMDHP'] if vec else ['FPHP']
    m = {'crc': 'CRC32', 'lse': 'ATOMICS', 'rcpc': 'LRCPC', 'rcpc-immo': 'ILRCPC', 'jsconv': 'JSCVT',
         'complxnum': 'FCMA', 'rdm': 'ASIMDRDM', 'dotprod': 'ASIMDDP', 'fp16fml': 'ASIMDFHM',
         'fptoint': 'FRINT', 'bf16': 'BF16', 'i8mm': 'I8MM', 'flagm': 'FLAGM', 'altnzcv': 'FLAGM2',
         'sb': 'SB', 'ccpp': 'DCPOP', 'ccdp': 'DCPODP', 'ssbs': 'SSBS', 'cssc': 'CSSC', 'mops': 'MOPS',
         'hbc': 'HBC', 'mte': 'MTE', 'rand': 'RNG', 'dit': 'DIT', 'fprcvt': 'FPRCVT', 'faminmax': 'FAMINMAX', 'fp8': 'F8CVT'}
    return [m.get(f, 'llvm:' + f)]
def executes(st):
    return not ('unsupported' in st or 'unmodeled' in st or 'not modeled' in st)
groups = collections.defaultdict(list)
for l in open(sys.argv[2] if len(sys.argv) > 2 else S + '/oracle.tsv'):
    p = l.rstrip('\n').split('\t')
    w, _, reqs, st, rep, dis, need = p
    R = set() if reqs == '-' else set(reqs.split(','))
    hard = [f for f in need.split(',') if f != '-' and not f.endswith('~')]
    soft = [f[:-1] for f in need.split(',') if f.endswith('~')]
    for f in list(hard):
        for par in PARENT.get(f, []):
            if par in hard: hard.remove(par)
    mnem, _, ops = dis.partition(' ')
    O = set()
    for f in hard: O.update(mapf(f, mnem, ops))
    under = O - R
    over = R - O
    ctor = rep.split(' ')[0].replace('Arm64.Instr.', '')
    ex = 'EXEC' if executes(st) else 'rejected'
    key = (ex, 'UNDER' if under else ('OVER' if over else 'ok'), ctor, mnem, ','.join(sorted(under)), ','.join(sorted(over)), ','.join(soft) if soft else '')
    groups[key].append(w + ' ' + dis)
with open(sys.argv[3] if len(sys.argv) > 3 else S + '/compare.txt', 'w') as out:
    for k in sorted(groups):
        v = groups[k]
        out.write('\t'.join(k) + '\t' + str(len(v)) + '\t' + ' | '.join(v[:3]) + '\n')
