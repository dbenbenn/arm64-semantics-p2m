#!/usr/bin/env python3
"""Check that the Arm64v101 bundles elaborate to the same constants as upstream's modules.

Usage: compare_consts_v101.py UPSTREAM_PROJECT ASM_VERIFY_DIR
UPSTREAM_PROJECT: a lake project on upstream's Lean in which `Specs.Dsl.Linux` is built. Both sides print, for every constant of the
published modules, its name and hashes of its type and value; module names inside generated names are mapped first."""
import collections, pathlib, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from make_bundles_v101 import order, bundle
ROOT = pathlib.Path(__file__).resolve().parent.parent; UP = pathlib.Path(sys.argv[1]).resolve(); ms = order(pathlib.Path(sys.argv[2]))
DUMP = r'''import Lean
import TOP
open Lean
def mods : NameSet := NameSet.empty |>.insertMany (LIST : Array Name)
#eval show CoreM Unit from do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "OUT" .write
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if mods.contains env.header.moduleNames[idx.toNat]! then
        h.putStrLn (n.toString ++ "\t" ++ ci.type.dbgToString.replace "\n" " " ++ "\t" ++ ((ci.value? (allowOpaque := true)).map (·.dbgToString.replace "\n" " ")).getD "-")
'''
def run(proj, names, out):
    f = out.with_suffix('.lean'); lst = '#[' + ', '.join('`' + n for n in names) + ']'
    f.write_text(DUMP.replace('TOP', names[-1]).replace('LIST', lst).replace('OUT', str(out)))
    r = subprocess.run(['lake', 'env', 'lean', str(f)], cwd=proj, capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout[-3000:] + r.stderr[-3000:])
tmp = ROOT / '.lake' / 'compare'; tmp.mkdir(parents=True, exist_ok=True); new = {m: 'Definitions.Def_' + bundle(m) for m in ms}
with ThreadPoolExecutor(2) as ex: list(ex.map(lambda a: run(*a), [(UP, ms, tmp / 'up101.txt'), (ROOT, list(new.values()), tmp / 'new101.txt')]))
back = {}
for m, n in new.items(): back[n] = m; back[n.replace('.', '_')] = m.replace('.', '_')
PAT = re.compile('|'.join(sorted(map(re.escape, back), key=len, reverse=True))); HYG = re.compile(r"\._@\.[A-Za-z0-9_.]*?\._hyg(?:Ctx\._hyg)?\.\d+")
def load(p):
    d = {}
    for l in open(p):
        n, t, v = (HYG.sub('._hyg', PAT.sub(lambda m: back[m[0]], x)) for x in l.rstrip('\n').split('\t', 2)); d[n] = (t, v)
    return d
# Names the compiler makes up; everything else is a name written in the source or an instance name.
GEN = re.compile(r'(noConfusion|noConfusionType|ctorIdx|toCtorIdx|recOn|casesOn|brecOn|below|rec|_f|_proof_\d+|_aux_\d+|match_\d+|congr_eq_\d+|_impl|'
                 r'_unsafe_rec|_sunfold|eq_\d+|splitter|ctorElim\w*)(\.|$)')
def fold(s):
    """Fold the lawful `==` instances that instance search picks differently in the two Lean versions, and unused-binder names."""
    for k in ('(Std.PreorderPackage.toBEq.{0} ', '(Std.LinearOrderPackage.toBEq', '(instBEqOfDecidableEq.{0} '):
        while (j := s.find(k)) >= 0:
            d, m = 0, j
            while True:
                d += (s[m] == '(') - (s[m] == ')')
                if d == 0: break
                m += 1
            s = s[:j] + '<BEQ>' + s[m + 1:]
    return re.sub(r'\b(x|y|a)\b(\._hyg)?', '_', s.replace('instBEqOption.', 'Option.instBEq.'))
a, b = load(tmp / 'up101.txt'), load(tmp / 'new101.txt'); both = set(a) & set(b); hand = {n for n in both if not GEN.search(n)}
rep = {'only upstream': set(a) - set(b), 'only bundles': set(b) - set(a), 'types differ': {n for n in both if a[n][0] != b[n][0]},
       'values differ': {n for n in both if a[n][1] != b[n][1]}}
print(f'upstream {len(a)}, bundles {len(b)}, shared {len(both)}, identical {sum(a[n] == b[n] for n in both)}')
for k, s in rep.items(): print(f'{k}: {len(s)}, of which not compiler-generated {sum(not GEN.search(n) for n in s)}')
left = sorted(n for n in hand if a[n] != b[n] and (fold(a[n][0]), fold(a[n][1])) != (fold(b[n][0]), fold(b[n][1])))
print(f'not compiler-generated and still different once `==` instances and binder names are folded: {len(left)}'); print(*left, sep='\n')
