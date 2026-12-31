#!/usr/bin/env python3
"""DeepMind's asm-verify v0.101.0 as prove2.me bundles: `AsmCore`, `Arm64.Trusted` and the specification language `Specs.Dsl`.

Usage: make_bundles_v101.py ASM_VERIFY_DIR DEFINITIONS_DIR COMMIT [--check]

From v0.101.0 on, the trusted semantics is spread over three packages, so make_bundles.py (one package) does not fit. Published are
the modules that `Specs.Dsl.Linux` imports (`Specs.Dsl.Ct` needs macros), except the syntax layers (`*.Surface.*`: elaborators that embed files):
  Arm64.Trusted.X.Y -> Def_Arm64v101_X_Y,  AsmCore.X.Y -> Def_Arm64v101_AsmCore_X_Y,  Specs.Dsl.X -> Def_Arm64v101_Specs_X
Namespaces stay upstream's. The changes: imports renamed, imports of the syntax layer removed, `meta import` made plain (or
dropped if a duplicate), interpolated strings written out. With --check nothing is written; every bundle is compared with upstream."""
import pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from make_bundles import desugar_interp
P = 'Arm64v101'; ROOTS = ['Specs.Dsl.Linux']
IMP = re.compile(r'^(public\s+)?(meta\s+)?import\s+(\S+)\s*$')
def surface(m): return '.Surface.' in m
def bundle(m):
    for a, b in (('Arm64.Trusted.', ''), ('AsmCore.', 'AsmCore_'), ('Specs.Dsl.', 'Specs_')):
        if m.startswith(a): return f"{P}_{b}{m[len(a):].replace('.', '_')}"
    raise SystemExit(f'unexpected module {m}')
def order(up):
    seen, out = set(), []
    def go(m):
        if m in seen or surface(m): return
        seen.add(m)
        for l in (up / (m.replace('.', '/') + '.lean')).read_text().split('\n'):
            if (x := IMP.match(l)): go(x[3])
        out.append(m)
    for r in ROOTS: go(r)
    return out
def transform(text, m, commit):
    out, notes, seen = [], [], set()
    for l in text.split('\n'):
        x = IMP.match(l)
        if not x: out.append(l); continue
        if surface(x[3]): notes.append(f'removed `import {x[3]}` (syntax layer, not published)'); continue
        new = 'Definitions.Def_' + bundle(x[3])
        if x[2]:
            if new in seen or re.search(rf'^public import {re.escape(x[3])}\s*$', text, re.M):
                notes.append(f'removed the second import `{l.strip()}`'); continue
            notes.append(f'`meta import {x[3]}` made a plain import')
        seen.add(new); out.append(f"{x[1] or ''}import {new}")
    body, n = desugar_interp('\n'.join(out))
    if n: notes.append(f'{n} interpolated strings written out as their elaboration `toString … ++ …`, because prove2.me rejects interpolated strings')
    out = body.split('\n'); end = out.index('-/')
    notice = ['', '/-', "MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream",
              f"google-deepmind/code-verification commit {commit}, file `asm-verify/{m.replace('.', '/')}.lean`):",
              f'every import renamed to its bundle `Definitions.Def_{P}_…`.'] + [f'Also {k}.' for k in notes] + ['No other change.', '-/']
    return '\n'.join(out[:end + 1] + notice + out[end + 1:])
def plain(t, new):
    if new: t = re.sub(r'\n/-\nMODIFIED for prove2\.me.*?\n-/\n', '', t, count=1, flags=re.S)
    return [l for l in t.split('\n') if not IMP.match(l)]
if __name__ == '__main__':
    up, dst, commit = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3]; ms = order(up)
    names = [bundle(m) for m in ms]; assert len(set(names)) == len(names)
    if '--check' in sys.argv:
        bad = [m for m in ms if plain(desugar_interp((up / (m.replace('.', '/') + '.lean')).read_text())[0], False) != plain((dst / f'Def_{bundle(m)}.lean').read_text(), True)]
        extra = {f.stem[4:] for f in dst.glob(f'Def_{P}_*.lean')} - set(names)
        print(len(ms), 'bundles;', 'differ:', bad, 'without upstream file:', sorted(extra)); sys.exit(bool(bad or extra))
    for m in ms: (dst / f'Def_{bundle(m)}.lean').write_text(transform((up / (m.replace('.', '/') + '.lean')).read_text(), m, commit))
    print(len(ms), 'bundles written')
