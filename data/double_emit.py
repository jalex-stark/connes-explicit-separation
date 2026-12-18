"""Emit untrusted finite data. Lean checks projection paths, support
coverage and every decoding condition against the actual board."""
from itertools import product
from pathlib import Path
import json, csv

def compatible(u,v):
    x,a=divmod(u,4)
    j,b=divmod(v,4)
    return ((a >> 1,a % 2,(a==1 or a==2))[j] ^
            (b >> 1,b % 2,(b==1 or b==2))[x]) == (j==x==2)

def layout(file):
    d=json.loads(Path(file).read_text())
    R,C=d["rows"],d["cols"]
    A,B=d["anchor"],d["mirror"]
    n,m=d["n"],d["m"]
    X,Y=[A[0]]+d["x"][1:],d["y"]
    assert len(X)==n and len(Y)==m
    assert len(set(X[1:]+A))==n-1+len(A)
    assert len(set(Y+[B]))==m+1
    def reach(u,v):
        i,a=divmod(u,4)
        j,b=divmod(v,4)
        return compatible(i,j) and compatible(4*R[i]+a,4*C[j]+b)
    assert all(reach(u,B) for u in A)
    old={(int(x)-1,int(y)-1) for x,y,_ in list(csv.reader(
        Path(d["src"]).read_text().splitlines(),delimiter='\t'))[1:]}
    U=[next((u for u in A if reach(u,v)),A[0]) for v in Y]
    assert all(reach(X[i] if i else U[j],Y[j]) for i,j in old)
    p,q=[0,6,4],[3,1,2]
    assert [R[i] for i in p]==[0,1,2] and [C[j] for j in q]==[0,1,2]
    def bridge(u,v):
        return next((i,j) for i,j in product(range(12),repeat=2)
            if R[i]==R[u] and C[j]==C[v] and compatible(u,j)
            and compatible(i,j) and compatible(i,v))
    lo=[bridge(u,v) for u,v in product(range(12),q)]
    hi=[bridge(u,v) for u,v in product(p,range(12))]
    def index(U,x,tag=""):
        return "some ("+tag+" "+str(U.index(x))+")" if x in U else "none"
    left=['some 0' if x in A else index(X,x) for x in range(48)]
    right=['some (.inr 0)' if x==B else index(Y,x,'.inl') for x in range(48)]
    print(len(old),"covered; counts",
          [[sum(x!='none' for x in L[i:i+16]) for i in (0,16,32)] for L in (left,right)])
    def decl(name,l,t,w):
        return f"def {name} : List {t} :=\n  ["+",\n    ".join(
            ",".join(str(x).replace("some ( ","some (").replace(", ",",") for x in l[i:i+w])
            for i in range(0,len(l),w))+"]\n"
    return '\n'.join([decl('rows',R,'J',12),decl('cols',C,'J',12),
        decl('across',lo,'(ℕ × ℕ)',10),decl('reverse',hi,'(ℕ × ℕ)',10),
        decl('left',left,'(Option (Fin 41))',8),decl('right',right,'(Option (Fin 41 ⊕ Fin 41))',5),
        decl('main',X,'ℕ',22),decl('target',Y,'ℕ',22),decl('copies',U,'ℕ',22),
        'def mirror : ℕ := '+str(B)])

if __name__=="__main__":
    raw=layout('double_braid41e_15_14_5.json')
    Path('DoubleData.lean').write_text('''import scratch.connes.DoublePlacement
import scratch.connes.DuoData

/-! DOUBLE §4. Finite data from double_emit.py. -/
namespace MIPStar.Connes.Double.First
open Square

'''+raw+'''

end MIPStar.Connes.Double.First
''')
