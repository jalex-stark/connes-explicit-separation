#!/usr/bin/env python3
"""Engine-free sanity checks for paper.tex (no TeX on the authoring machine)."""
import re, sys
t = open(sys.argv[1]).read()
body = re.sub(r'\\begin\{Verbatim\}.*?\\end\{Verbatim\}', '', t, flags=re.S)
err = 0
def rep(msg):
    global err; err += 1; print(msg)
# environments
stack = []
for m in re.finditer(r'\\(begin|end)\{([^}]+)\}', body):
    if m.group(1) == 'begin': stack.append(m.group(2))
    else:
        if not stack or stack[-1] != m.group(2): rep('env mismatch at %d: %s vs %s' % (m.start(), stack[-1:] , m.group(2)))
        else: stack.pop()
if stack: rep('unclosed env %s' % stack)
# braces per paragraph
for k, par in enumerate(body.split('\n\n')):
    s = re.sub(r'\\[{}]', '', par)
    if s.count('{') != s.count('}'): rep('brace imbalance in paragraph %d: %s' % (k, par[:80].replace('\n', ' ')))
    if par.count(r'\(') != par.count(r'\)'): rep('inline math imbalance: ' + par[:80])
    if par.count(r'\[') - par.count(r'\\[') != par.count(r'\]'): rep('display imbalance: ' + par[:80])
    if par.count(r'\left') != par.count(r'\right') - par.count(r'\rightarrow'): pass
for pat, name in [(r'\*\*', 'bold marker'), (r'`[^`\']', 'backtick'), (r'\]\(\.\.', 'md link'), (r'[^\x00-\x7f]', 'non-ascii')]:
    for m in re.finditer(pat, body):
        ctx = body[max(0, m.start()-40):m.end()+20].replace('\n', ' ')
        if name == 'backtick' and body[m.start():m.start()+2] == '``': continue
        rep('%s: %s' % (name, ctx))
# unescaped specials outside math
nomath = re.sub(r'\\\(.*?\\\)|\\\[.*?\\\]', '', body, flags=re.S)
for m in re.finditer(r'(?<!\\)[_#%$]|(?<!\\)\^', nomath):
    ctx = nomath[max(0, m.start()-40):m.end()+20].replace('\n', ' ')
    if '#1' in ctx or '#2' in ctx or ctx.lstrip().startswith('%') or '% ' in ctx: continue
    rep('unescaped %r: %s' % (m.group(0), ctx))
# & outside tables
tabless = re.sub(r'\\begin\{longtable\}.*?\\end\{longtable\}', '', nomath, flags=re.S)
for m in re.finditer(r'(?<!\\)&', tabless): rep('stray &: ' + tabless[max(0, m.start()-40):m.end()+20])
print('issues:', err)
