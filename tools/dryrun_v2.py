#!/usr/bin/env python3
"""Private dry run of the v2 bundles (Definitions/Def_Arm64V2_*.lean) under the probe prefix
P2mProbeArm64V2, dependencies first. v1 bundles are imported from their real published names.
State in dryrun/state-v2.json; monitor section `arm64-v2-dryrun`. Resumable."""
import json, os, pathlib, re, sys, time
sys.path.insert(0, os.path.expanduser('~/.claude/skills/prove2me/scripts'))
sys.path.insert(0, os.path.expanduser('~/.claude/skills/monitor'))
import p2m, section

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / 'Definitions'; ST = ROOT / 'dryrun/state-v2.json'
IMP = re.compile(r'^\s*public\s+import\s+Definitions\.Def_(Arm64V2_\S+)\s*$', re.M)
mods = {f.stem[len('Def_'):]: f.read_text() for f in sorted(SRC.glob('Def_Arm64V2_*.lean'))}
deps = {n: IMP.findall(t) for n, t in mods.items()}
state = json.loads(ST.read_text()) if ST.exists() else {}
def probe(n): return 'P2mProbe' + n
def save(): ST.write_text(json.dumps(state, indent=1, sort_keys=True))
def mon(st='running', alert=None):
    done = sum(1 for v in state.values() if v.get('status') == 'PUBLISHED')
    section.publish('arm64-v2-dryrun', title='Arm64 v2: private publish dry run', state=st,
        phases=[{'name': 'Bundles published', 'done': done, 'total': len(mods)}],
        alerts=[alert] if alert else [], owner='Claude session bac52559',
        processes=[{'label': 'dry run', 'match': r'dryrun_v2\.py'}], heartbeat_secs=120)
def body(n):
    t = mods[n].replace('Definitions.Def_Arm64V2_', 'Definitions.Def_P2mProbeArm64V2_')
    return {"definition_name": probe(n), "definition_title": f"Private dry run: {n}", "definition": t,
            "natural_language_statement": "Private dry run of the v2 Arm64 semantics bundles. To be deprecated.",
            "source": "arm64-semantics-p2m v2 (Apache 2.0); private dry run.", "private": True}
while True:
    pending = [n for n in mods if state.get(n, {}).get('status') != 'PUBLISHED']
    if not pending: mon('done'); print('all published'); break
    for n in pending:
        if state.get(n, {}).get('job_id') and state[n]['status'] not in ('FAILED', 'ERROR'):
            r = p2m.call('GET', f"/publish-jobs/{state[n]['job_id']}")
            state[n]['status'] = r.get('status'); state[n]['error'] = r.get('error_message', '')
            if r.get('theorem_id'): state[n]['id'] = r['theorem_id']
    ready = [n for n in pending if n not in state and all(state.get(d, {}).get('status') == 'PUBLISHED' for d in deps[n])]
    for n in ready:
        r = p2m.call('POST', '/submit-definition', body(n))
        state[n] = {'job_id': r.get('job_id'), 'status': r.get('status'), 'error': ''}
        if not r.get('job_id'): state[n].update(status='ERROR', error=json.dumps(r)[:1000])
        time.sleep(2)
    save()
    failed = [n for n in mods if state.get(n, {}).get('status') in ('FAILED', 'ERROR')]
    active = [n for n in mods if state.get(n, {}).get('status') not in (None, 'PUBLISHED', 'FAILED', 'ERROR')]
    if failed and not active and not ready:
        mon('failed', 'failed: ' + ', '.join(failed)); print('FAILED', failed)
        for n in failed: print(n, state[n]['error'][:2000])
        break
    mon(); time.sleep(30)
