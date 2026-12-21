#!/usr/bin/env python3
r"""Purpose-built converter from paper/PAPER.md to paper/paper.tex.

It handles exactly the constructs this paper uses (headings, \( \) and \[ \]
math with \tag, pipe tables, fenced blocks, bullet and numbered lists, block
quotes, emphasis, code spans, links).  It is not a general Markdown converter.
Usage: md2tex.py PAPER.md paper.tex
"""
import re, sys
src, dst = sys.argv[1:3]
L = open(src).read().split('\n')

UNI = {'→': r'\ensuremath{\to}', '−': r'\ensuremath{-}', '×': r'\ensuremath{\times}',
       '·': r'\ensuremath{\cdot}', '§': r'\S{}', '–': '--', '—': '---', '“': '``', '”': "''",
       '’': "'", '‘': '`', 'ø': r'\o{}', 'é': r"\'e", 'í': r"\'{\i}", '…': r'\dots{}',
       '≤': r'\ensuremath{\le}', '≥': r'\ensuremath{\ge}'}
ASCII = {'∃': 'exists', '∀': 'forall', '∧': '/\\', '≤': '<=',
         '↑': '^', '│': '|', '─': '-', '└': '+', '┘': '+', '↕': '|', '→': '>', '←': '<', '·': '.', '−': '-', '–': '-'}

def uni(s):
    for k, v in UNI.items():
        s = s.replace(k, v)
    return s

def esc_code(s):
    out = ''
    for ch in s:
        if ch in '_#&%$': out += '\\' + ch
        elif ch == '{': out += r'\{'
        elif ch == '}': out += r'\}'
        elif ch == '\\': out += r'\textbackslash{}'
        elif ch == '^': out += r'\^{}'
        elif ch == '~': out += r'\~{}'
        elif ch == '.': out += r'.\allowbreak{}'
        elif ch == '×': out += r'\ensuremath{\times}'
        else: out += ch
    return out

def esc_url(s):
    return s.replace('#', r'\#').replace('_', r'\_').replace('%', r'\%')

def inline(s):
    keep = []
    def put(x):
        keep.append(x); return '\x00%d\x00' % (len(keep) - 1)
    s = re.sub(r'\\\((.+?)\\\)', lambda m: put(r'\(' + uni(m.group(1)) + r'\)'), s)
    s = re.sub(r'`([^`]+)`', lambda m: put(r'\code{' + esc_code(m.group(1)) + '}'), s)
    def link(m):
        text, url = m.group(1), m.group(2)
        if url.startswith('../'):
            return put(r'\repo{%s}{%s}' % (esc_url(url[3:]), inline_rest(text)))
        return put(r'\href{%s}{%s}' % (esc_url(url), inline_rest(text)))
    s = re.sub(r'\[([^\]]+)\]\(([^)\s]+)\)', link, s)
    s = inline_rest(s)
    while '\x00' in s:
        s = re.sub('\x00(\\d+)\x00', lambda m: keep[int(m.group(1))], s)
    return s

def inline_rest(s):
    s = s.replace('\\*', '\x01')
    for ch in '&%#_$':
        s = s.replace(ch, '\\' + ch)
    s = re.sub(r'\*\*(.+?)\*\*', r'\\textbf{\1}', s)
    s = re.sub(r'\*(.+?)\*', r'\\emph{\1}', s)
    s = s.replace('\x01', r'\ensuremath{{}^*}')
    s = re.sub(r'"([^"]+)"', r"``\1''", s)
    return uni(s)

def display(block):
    body = '\n'.join(block)
    tags = re.findall(r'\\tag\{[^}]*\}', body)
    body = re.sub(r'\s*\\tag\{[^}]*\}', '', body)
    body = uni(body.strip())
    body = re.sub(r'\\\\(\s*\n\s*)\[', r'\\\\\1{}[', body)
    assert body.startswith(r'\[') and body.endswith(r'\]'), body
    inner = '\n'.join(x for x in body[2:-2].split('\n') if x.strip())
    return '\\[\n' + inner + ('\n' + tags[0] if tags else '') + '\n\\]'

def table(rows):
    keep = []
    def prot(r):
        return re.sub(r'\\\(.+?\\\)|`[^`]+`', lambda m: (keep.append(m.group(0)), '\x02%d\x02' % (len(keep) - 1))[1], r)
    cells = []
    for r in rows:
        r = prot(r.strip())
        c = [x.strip() for x in r.strip('|').split('|')]
        c = [re.sub('\x02(\\d+)\x02', lambda m: keep[int(m.group(1))], x) for x in c]
        cells.append(c)
    head, align, body = cells[0], cells[1], cells[2:]
    n = len(head)
    if not all(len(r) == n for r in cells):
        raise ValueError("wrong number of table cells")
    # Fractions of the available width after subtracting intercolumn padding.
    by_heading = {
        "Work": (0.232, 0.145, 0.114, 0.275, 0.232),
        "Lean theorem": (0.346, 0.129, 0.113, 0.089, 0.321),
        "Construction": (0.310, 0.180, 0.185, 0.323),
        "Level": (0.213, 0.350, 0.435),
    }
    widths = by_heading.get(head[0], {2: (0.354, 0.644), 3: (0.204, 0.396, 0.398)}.get(n))
    out = [r'{\small', r'\setlength{\tabcolsep}{4pt}']
    if widths:
        assert len(widths) == n and sum(widths) <= 1
        out.append(r'\setlength{\cellpool}{\dimexpr\linewidth-%d\tabcolsep\relax}' % (2*(n-1)))
        spec = ''.join(r'>{\raggedright\arraybackslash}p{%.3f\cellpool}' % w for w in widths)
    else:
        spec = ''.join('r' if a.endswith(':') else 'l' for a in align)
    out += [r'\begin{longtable}{@{}%s@{}}' % spec, r'\toprule']
    out.append(' & '.join(r'\textbf{%s}' % inline(h) if h else '' for h in head) + r' \\')
    out.append(r'\midrule\endhead')
    for r in body:
        out.append(' & '.join(inline(x) for x in r) + r' \\[2pt]')
    out += [r'\bottomrule', r'\end{longtable}', '}']
    return '\n'.join(out)

out = []
i = 0
state = {'list': None, 'made_title': False, 'appendix': False}
title = subtitle = author = None

def close_list():
    if state['list']:
        out.append(r'\end{%s}' % state['list']); state['list'] = None

para = []
def flush():
    if para:
        text = ' '.join(x.strip() for x in para)
        if text.startswith('**Abstract.**'):
            out.append(r'\begin{abstract}' + '\n' + inline(text[len('**Abstract.**'):].strip()) + '\n' + r'\end{abstract}')
        else:
            out.append(inline(text))
        out.append('')
        para.clear()

while i < len(L):
    ln = L[i]
    st = ln.strip()
    indented = ln.startswith('  ')
    if st.startswith('```'):
        flush()
        j = i + 1; blk = []
        while not L[j].strip().startswith('```'):
            blk.append(''.join(ASCII.get(c, c) for c in L[j])); j += 1
        out.append(r'\begin{Verbatim}[fontsize=\small]' + '\n' + '\n'.join(blk) + '\n' + r'\end{Verbatim}')
        out.append('')
        i = j + 1; continue
    if st.startswith(r'\['):
        flush()
        blk = []; j = i
        while True:
            blk.append(L[j].strip() if L[j].strip() in (r'\[', r'\]') else L[j])
            if L[j].strip().endswith(r'\]'): break
            j += 1
        if out and out[-1] == '': out.pop()
        out.append(display(blk))
        i = j + 1; continue
    if st.startswith('|'):
        flush(); close_list()
        j = i; rows = []
        while j < len(L) and L[j].strip().startswith('|'):
            rows.append(L[j]); j += 1
        out.append(table(rows)); out.append('')
        i = j; continue
    if st.startswith('#'):
        flush(); close_list()
        lvl = len(st) - len(st.lstrip('#')); h = st[lvl:].strip()
        if lvl == 1:
            title = h
        elif lvl == 2:
            if h == 'References':
                out.append(r'\section*{References}')
            elif h.startswith('Appendix A.'):
                out.append(r'\appendix' + '\n' + r'\section{%s}' % inline(h[len('Appendix A.'):].strip()))
            else:
                out.append(r'\section{%s}' % inline(re.sub(r'^(?:\d+|Appendix [A-Z])\.\s*', '', h)))
        else:
            mm = re.match(r'^([A-Z0-9]+\.\d+)\.\s*(.*)$', h)
            out.append((r'\subsection{%s}' % inline(mm.group(2))) if mm else (r'\subsection*{%s}' % inline(h)))
        out.append(''); i += 1; continue
    if not state['made_title'] and title and st.startswith('*') and st.endswith('*') and not st.startswith('**'):
        subtitle = st.strip('*'); i += 1; continue
    if not state['made_title'] and subtitle and st and not st.startswith(('>', '#', '*', '|')):
        # The first plain line after the subtitle is the author line.
        out.append(r'\title{%s\\[4pt]\large %s}' % (inline(title), inline(subtitle)))
        out.append(r'\author{%s\thanks{See the section on verification status and provenance for how this paper was produced.}}' % inline(st))
        out.append(r'\date{Draft of \today}' + '\n' + r'\maketitle' + '\n')
        state['made_title'] = True; i += 1; continue
    if st.startswith('> '):
        flush(); close_list()
        blk = []
        while i < len(L) and L[i].strip().startswith('>'):
            blk.append(L[i].strip()[1:].strip()); i += 1
        out.append(r'\begin{quote}\small' + '\n' + inline(' '.join(blk)) + '\n' + r'\end{quote}'); out.append('')
        continue
    m = re.match(r'^(\*|\d+\.)\s+(.*)$', ln)
    if m:
        flush()
        kind = 'itemize' if m.group(1) == '*' else 'enumerate'
        if state['list'] != kind:
            close_list(); out.append(r'\begin{%s}' % kind); state['list'] = kind
        out.append(r'\item ' + inline(m.group(2)))
        i += 1; continue
    if st == '':
        flush()
        if state['list']:
            j = i
            while j < len(L) and L[j].strip() == '': j += 1
            nxt = L[j] if j < len(L) else ''
            if not (nxt.startswith('  ') or re.match(r'^(\*|\d+\.)\s+', nxt)):
                close_list(); out.append('')
        i += 1; continue
    if state['list'] and indented:
        out.append(inline(st)); i += 1; continue
    if state['list'] and not indented:
        close_list(); out.append('')
    para.append(ln); i += 1
flush(); close_list()

PRE = r'''\documentclass[11pt,a4paper]{article}
% Hand-maintained preamble; body generated from PAPER.md by tools/md2tex.py.
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{array,booktabs,longtable}
\usepackage{fancyvrb}
\usepackage{microtype}
\usepackage[colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue]{hyperref}
% Artifact repository.
\newcommand{\repourl}{https://github.com/jalex-stark/connes-explicit-separation/blob/main}
\newcommand{\repo}[2]{\href{\repourl/#1}{#2}}
\newcommand{\code}[1]{\texttt{#1}}
\newlength{\cellpool}
\setlength{\LTleft}{0pt}\setlength{\LTright}{\fill}
\setlength{\parskip}{4pt plus 1pt}
\sloppy
\begin{document}
'''
body = '\n'.join(out)
body = body.replace(r'{e+|\alpha_{uv}|z_0\over\|S\|_{\rm F}}', r'\frac{e+|\alpha_{uv}|z_0}{\|S\|_{\rm F}}')
body = re.sub(r'\n{3,}', '\n\n', body)
open(dst, 'w').write(PRE + body + '\n\\end{document}\n')
