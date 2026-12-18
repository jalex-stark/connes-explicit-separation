#!/usr/bin/env python3
"""Build the public Lean tree from the working sources.

The working development lives in a larger private project under the module
prefix `scratch.connes.`, and its files import far more than the two headline
theorems use.  `tools/needed_modules.txt` is the set of modules that contain
at least one constant in the kernel-level dependency closure of
`Double.First.closed` or `Clip57.separation` (computed by a Lean script over
the compiled environment).  This script copies exactly those modules,
renames them, and rewrites their import lines:

  scratch.connes.AltPort.X -> GaoYuZhi.X   (third_party/gao-yu-zhi/)
  scratch.connes.X         -> Connes.X
  LeanMipstar.X            -> LeanMipstar.X

An import of a module outside the needed set is replaced by that module's own
imports, recursively, so nothing reachable is lost.  Outside third_party, an
import of any GaoYuZhi module becomes an import of `GaoYuZhi.Interface`.
Needed modules also contain declarations that neither theorem uses and that
refer to modules outside the needed set; those declarations are listed in
`tools/dropped_declarations.txt` (module, first line, last line, name) and
their source lines are removed.  After that some `open` commands name
namespaces that no longer exist (`tools/removed_opens.json`) and some
`variable` commands mention removed types (`tools/source_patches.json`);
those are removed too.  Nothing else is changed.

Usage: restructure.py SNAPSHOT_SRC PROJECT_ROOT BASE_ROOT OUT_ROOT
"""
import json, os, re, sys
snap, proj, base, out = sys.argv[1:5]
here = os.environ.get('RESTRUCTURE_CONFIG') or os.path.dirname(os.path.abspath(__file__))
N = set(open(os.path.join(here, 'needed_modules.txt')).read().split())
extra_path = os.path.join(here, 'extra_imports.json')
EXTRA = json.load(open(extra_path)) if os.path.exists(extra_path) else {}
patch_path = os.path.join(here, 'source_patches.json')
PATCHES = json.load(open(patch_path)) if os.path.exists(patch_path) else {}
opens_path = os.path.join(here, 'removed_opens.json')
OPENS = json.load(open(opens_path)) if os.path.exists(opens_path) else {}
DROP = {}
drop_path = os.path.join(here, 'dropped_declarations.txt')
if os.path.exists(drop_path):
    for l in open(drop_path):
        mod, a_, b_, name = l.split()
        if int(a_) > 0:
            DROP.setdefault(mod, []).append((int(a_), int(b_), name))
dropped_total = 0
IMP = re.compile(r'^(\s*)((?:public\s+|private\s+|meta\s+)*)import\s+(all\s+)?([\w.]+)\s*$')
PORT = 'scratch.connes.AltPort.'
KIT = 'scratch.connes.MatrixKit'      # reworked from the port; kept with the third-party code


def third(m):
    return m.startswith(PORT) or m == KIT or m.startswith(KIT + '.')


def path(m):
    rel = m.replace('.', '/') + '.lean'
    roots = [base] if m.startswith('LeanMipstar') else [snap, proj]
    for r in roots:
        p = os.path.join(r, rel)
        if os.path.exists(p):
            return p
    return None


def is_project(m):
    return m.startswith('scratch.') or m.startswith('LeanMipstar.')


_imports = {}


def imports(m):
    if m not in _imports:
        r = []
        p = path(m)
        assert p, 'missing source for ' + m
        for l in open(p):
            mo = IMP.match(l)
            if mo:
                assert not mo.group(3), (m, l)
                r.append(('public' in mo.group(2), mo.group(4)))
        _imports[m] = r
    return _imports[m]


_res = {}


def resolve(m):
    """Needed modules and external modules that stand in for an import of m."""
    if not is_project(m):
        return [m]
    if m in N:
        return [m]
    if m not in _res:
        _res[m] = []          # project imports are acyclic
        acc = []
        for _, d in imports(m):
            for x in resolve(d):
                if x not in acc:
                    acc.append(x)
        _res[m] = acc
    return _res[m]


def newname(m):
    if m.startswith(PORT):
        return 'GaoYuZhi.' + m[len(PORT):]
    if m == KIT or m.startswith(KIT + '.'):
        return 'GaoYuZhi.' + m[len('scratch.connes.'):]
    if m.startswith('scratch.connes.'):
        return 'Connes.' + m[len('scratch.connes.'):]
    return m


def dest(m):
    n = newname(m).replace('.', '/') + '.lean'
    if third(m):
        return os.path.join(out, 'third_party/gao-yu-zhi', n)
    return os.path.join(out, n)


interface = set()
KIT_HEADER = """/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
"""
count = {'port': 0, 'ours': 0, 'base': 0}
for m in sorted(N):
    text = open(path(m)).read()
    src = text.split('\n')
    is_port = third(m)
    is_module_file = bool(re.search(r'^module\s*$', text, flags=re.M))
    new = []          # (public, name)

    def add(pub, y):
        for k, (p0, y0) in enumerate(new):
            if y0 == y:
                new[k] = (p0 or pub, y0)
                return
        new.append((pub, y))

    for pub, d in imports(m):
        for x in resolve(d):
            if is_port:
                assert not (x.startswith('scratch.') and not third(x)), (m, x)
            y = newname(x)
            if not is_port and third(x):
                interface.add(y)
                y = 'GaoYuZhi.Interface'
            add(pub, y)
    for y in EXTRA.get(newname(m), []):
        add(is_module_file, y)
    # Declarations that are not used by either headline theorem and that refer
    # to modules outside the needed set are removed (whole source lines).
    gone, names = set(), set()
    for a_, b_, name in DROP.get(m, []):
        gone.update(range(a_, b_ + 1))
        names.add(name.split('.')[-1])
        k = a_ - 1          # command prefixes such as `omit [..] in` sit on the lines above
        while k >= 1 and re.search(r'(^|\s)in\s*$', src[k - 1]) and not src[k - 1].lstrip().startswith('--'):
            gone.add(k)
            k -= 1
    if gone:
        dropped_total += len(DROP[m])
        kept = []
        for k, l in enumerate(src, 1):
            if k in gone:
                continue
            mo = re.match(r'\s*#print axioms\s+([\w.\'!?]+)', l)
            if mo and mo.group(1).split('.')[-1] in names:
                continue
            kept.append(l)
        src = kept
    # `open` of a namespace that no longer exists after the cut.
    for ns in OPENS.get(newname(m), []):
        fixed = []
        for l in src:
            mo = re.match(r'^(\s*open\s+)(?!scoped\b)(.*)$', l)
            if mo and re.search(r'(?<![\w.])' + re.escape(ns) + r'(?![\w.])\s*(\(|hiding\b|renaming\b)', mo.group(2)):
                continue      # qualified open: the whole command goes
            if mo and re.search(r'(?<![\w.])' + re.escape(ns) + r'(?![\w.])', mo.group(2)):
                rest = re.sub(r'(?<![\w.])' + re.escape(ns) + r'(?![\w.])\s*', '', mo.group(2)).strip()
                if rest and rest != 'in':
                    fixed.append(mo.group(1) + rest)
                continue
            fixed.append(l)
        src = fixed
    lines, done = [], False
    for l in src:
        if IMP.match(l):
            if not done:
                lines += [('public import ' if p else 'import ') + y for p, y in new]
                done = True
            continue
        lines.append(l)
    assert done or not new, m
    body = '\n'.join(lines)
    for pt in PATCHES.get(newname(m), []):
        assert pt.get('all') or body.count(pt['old']) >= 1, (m, pt['old'])
        assert pt.get('all') or body.count(pt['old']) == 1, (m, pt['old'])
        body = body.replace(pt['old'], pt['new'])
    if m == KIT or m.startswith(KIT + '.'):
        # The agent that wrote MatrixKit called it original.  It shares many
        # lines with the Gao-Yu-Zhi files, so say what it is instead.
        body = re.sub(r'Original proof', 'Proof', body)
        body = re.sub(r'\b[Oo]riginal (?=Mathlib-native)', '', body)
        body = body.replace('single self-contained Mathlib-native proof', 'single Mathlib-native file')
        assert 'riginal' not in body, m
        body = KIT_HEADER + body
    p = dest(m)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w').write(body)
    count['port' if is_port else 'base' if m.startswith('LeanMipstar') else 'ours'] += 1

hdr = '''/-
The single point of contact between this project and the third-party code in
this directory.

Everything under `GaoYuZhi/` except this file and `GaoYuZhi/MatrixKit*` is a
port, to Lean 4.28 and Mathlib v4.28.0, of files from

  Minbo Gao, Tianshi Yu and Lihong Zhi,
  explicit-linear-system-game-formalization
  https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
  commit 714041680d5a7125d0f475d63241e433fce65713

The mathematics and the original Lean proofs are theirs.  `GaoYuZhi/MatrixKit`
is a matrix-analysis support library that an AI agent rewrote against Mathlib
with their code in view; it shares many lines with their files and is treated
here as derived from their work.  No module of the `Connes` library imports any
`GaoYuZhi` module other than this one.  See `../README.md` for what is used and
for the licence position.
-/
module

'''
p = os.path.join(out, 'third_party/gao-yu-zhi/GaoYuZhi/Interface.lean')
open(p, 'w').write(hdr + '\n'.join('public import ' + y for y in sorted(interface)) + '\n')
# Hand-written replacements for generated files (path relative to the output root).
ov = os.path.join(here, 'overrides')
for dp, _, fs in os.walk(ov):
    for f in fs:
        q = os.path.join(out, os.path.relpath(os.path.join(dp, f), ov))
        if q.endswith(".lean.txt"):
            q = q[:-4]
        assert os.path.exists(q), q
        open(q, 'w').write(open(os.path.join(dp, f)).read())
print(count, 'interface imports', len(interface), 'declarations dropped', dropped_total)
