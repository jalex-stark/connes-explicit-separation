#!/usr/bin/env python3
"""Rebuild the audited closure of scratch.connes.Clip57 module by module.

Adapted from the script used in the audit (job 1217-c644): each module is
compiled with `lean -o` in dependency order (deps.json), four at a time, into
./out.  Run it through `lake env` so that Mathlib and the four trusted-base
modules are on LEAN_PATH:

    lake exe cache get
    lake build
    lake env python3 rebuild.py
    LEAN_PATH="$PWD/out:$(lake env printenv LEAN_PATH)" lake env lean Check.lean

Peak memory in the audit was 5.7 GB with four workers; wall time about 30 min.
"""
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

R = os.path.dirname(os.path.abspath(__file__))
deps = json.load(open(os.path.join(R, 'deps.json')))
missing = [m for m in deps if not os.path.exists(os.path.join(R, m.replace('.', '/') + '.lean'))]
if missing:
    sys.exit('%d source modules are missing (e.g. %s). See lean/WITHHELD.md.'
             % (len(missing), missing[0]))
out = os.path.join(R, 'out')
env = dict(os.environ)
env['LEAN_PATH'] = out + ':' + env['LEAN_PATH']
workers = int(os.environ.get('WORKERS', '4'))
done, running, failed = set(), {}, []

def go(m):
    p = m.replace('.', '/')
    o = '%s/%s.olean' % (out, p)
    os.makedirs(os.path.dirname(o), exist_ok=True)
    r = subprocess.run(['lean', '-j1', '-s', '65536', '-o', o, '%s/%s.lean' % (R, p)],
                       env=env, capture_output=True, text=True)
    return m, r.returncode, r.stdout[-3000:] + r.stderr[-2000:]

with ThreadPoolExecutor(workers) as ex:
    while len(done) < len(deps) and not failed:
        for m in deps:
            if m not in done and m not in running and all(d in done for d in deps[m]) and len(running) < workers:
                running[m] = ex.submit(go, m)
        fs, _ = wait(running.values(), return_when=FIRST_COMPLETED)
        for f in fs:
            m, rc, o = f.result()
            del running[m]
            if rc:
                failed.append(m); print('FAIL', m, o, flush=True)
            else:
                done.add(m)
                if 'sorry' in o or 'axioms' in o:
                    print(m, o.strip()[-600:], flush=True)
print('built', len(done), 'of', len(deps), 'failed', failed, flush=True)
sys.exit(1 if failed else 0)
