"""Reconstruct the 3x3 table from the payload and slot assignments,
then check every weight and winning entry against the table compared with Lean by Check.lean.
Counts and file output are supplementary, never Lean premises.
"""
from pathlib import Path
from itertools import product
import hashlib, json
from double_emit import compatible

DATA = Path(__file__).resolve().parent

def read(log):
    raw = Path(log).read_text().splitlines()
    head = [s for s in raw if s.startswith('G ')]
    weights = [tuple(map(int,s.split()[1:])) for s in raw if s.startswith('W ')]
    wins = [tuple(map(int,s.split()[1:])) for s in raw if s.startswith('V ')]
    return head,weights,wins

def check():
    f = json.loads((DATA / 'double_braid41e_15_14_5.json').read_text())
    masks = {(int(i)-1,int(j)-1):int(m,16) for i,j,m in
             map(str.split,(DATA / f['src']).read_text().splitlines()[1:])}
    left={u:i for i,u in enumerate(f['x']) if u is not None}
    left.update({u:0 for u in f['anchor']})
    right={v:j for j,v in enumerate(f['y'])}
    right[f['mirror']]=-1
    def letters(q,active):
        return [(u,a) for u in range(16*q,16*q+16) for a in range(4 if u in active else 1)]
    def wins(u,a,v,b):
        i,s=divmod(u,4)
        j,t=divmod(v,4)
        if not compatible(i,j) or not compatible(4*f['rows'][i]+s,4*f['cols'][j]+t):return False
        if u not in left or v not in right:return True
        x,y=left[u],right[v]
        if y==-1:return x!=0 or a==b
        return (masks.get((x,y),0xffff)>>(4*a+b))&1
    H,W,V=read(DATA / 'double_table.txt')
    assert H==['G double 3 3 61 58']
    assert sorted(W)==[(x,y,1) for x,y in product(range(3),repeat=2)]
    match=set()
    for x,y in product(range(3),repeat=2):
        A,B=letters(x,left),letters(y,right)
        assert len(A)==61 and len(B)==58
        d=0
        for i,(u,a) in enumerate(A):
            for j,(v,b) in enumerate(B):
                if wins(u,a,v,b):
                    match.add((x,y,i,j))
                    d+=1
        print(x,y,d)
    assert len(V)==len(match) and set(V)==match
    print(len(match),'exact wins on',9*61*58,'entries')
    text=''.join(' '.join(map(str,(tag,*t)))+'\n' for tag,L in [('W',W),('V',V)] for t in L)
    text=H[0]+'\n'+text
    print(hashlib.sha256(text.encode()).hexdigest())
    assert text.encode() == (DATA / 'double_table.txt').read_bytes()

if __name__=='__main__':check()
