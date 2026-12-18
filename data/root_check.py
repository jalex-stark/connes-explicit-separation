#!/usr/bin/env python3
"""Integer verifier of exact root gaps. No numerical solver, no tolerances.
The only algebra used for the tables is signed central-commutator relations.
Run with Python assertions enabled.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from shear_gap import D, ALPH, free, inv, ball, relations
from shear_sym import maps


def partition():
    words=ball(4)
    idx={w:i for i,w in enumerate(words)}
    # Exact equality or additive cost in instances of signed relators.
    parent=list(range(len(words)))
    costs=[0]*len(parent)
    def find(i):
        if parent[i]!=i:
            j=parent[i]
            parent[i]=find(j)
            costs[i]+=costs[j]
        return parent[i]
    def merge(a,b,cost):
        i,j=idx[a],idx[b]
        p,q=find(i),find(j)
        if p==q:
            return False
        parent[max(p,q)]=min(p,q)
        costs[max(p,q)]=costs[i]+costs[j]+cost
        return True
    for w in relations():
        for k in range(len(w)):
            v=w[k:]+w[:k]
            for j in range(len(v)+1):
                if max(j,len(v)-j)<=4:
                    merge(v[:j],inv(v[j:]),1)
    change=True
    while change:
        change=False
        for i,w in enumerate(words):
            r=find(i)
            if r==i:
                continue
            v=words[r]
            k=costs[i]
            change |= merge(inv(w),inv(v),k)
            for x in ALPH:
                for a,b in ((w+(x,),v+(x,)),((x,)+w,(x,)+v)):
                    a,b=free(a),free(b)
                    if len(a)<=4 and len(b)<=4:
                        change |= merge(a,b,k)
    c={w:words[find(i)] for i,w in enumerate(words)}
    assert len(set(c.values()))==6145
    print("reduced words",len(words),"classes",len(set(c.values())),
          "maximum signed relation uses",max(costs))
    return c,dict(zip(words,costs))


def basis(c,keep):
    """Only to select and order the indices. No equality is inferred from a symmetry."""
    def orbit(w):
        return min(c[tuple(s[x] for x in w)] for s in maps())
    b=sorted(set(c[w] for w in ball(2) if w))
    order=sorted(set(map(orbit,b)),key=lambda w:(len(w),w))
    chosen=[w for w in b if order.index(orbit(w)) in keep]
    return sorted(chosen,key=lambda w:order.index(orbit(w)))


def positive(g):
    """Fraction-free symmetric elimination. At step j, g[j][j] is minor j+1."""
    n=len(g)
    t=[r.copy() for r in g]
    prior=1
    pivots=[]
    for j in range(n):
        v=t[j][j]
        assert v>0
        pivots.append(Fraction(v,prior))
        for k in range(j+1,n):
            for l in range(k,n):
                m,r=divmod(v*t[k][l]-t[j][k]*t[j][l],prior)
                assert not r
                t[k][l]=m
        prior=v
    print("positive leading minors",n,"determinant bits",prior.bit_length(),
          "least LDL pivot ≥",min(pivots).__floor__())


def check(file,c,costs):
    header,*rows=file.read_text().splitlines()
    a,b,den,*keep=map(int,header.split())
    assert a>0 and b>0 and den>0 and den%b==0
    u=basis(c,keep)
    G=[list(map(int,r.split())) for r in rows]
    assert len(G)==len(u)==len(set(u))
    assert all(len(r)==len(u) for r in G)
    assert all(G[j][i]==x for i,r in enumerate(G) for j,x in enumerate(r))
    print(file.name,"sha256",sha256(file.read_bytes()).hexdigest())
    print("lambda",Fraction(a,b),"denominator",den,"basis",len(u))
    positive(G)
    # N*(D^2-lambda*D) - sum G[i,j] (u_i-1)^*(u_j-1).
    lap={():12,**{(x,):-1 for x in ALPH}}
    R=Counter()
    for x,m in lap.items():
        R[x]-=a*(den//b)*m
        for y,n in lap.items():
            R[free(x+y)]+=den*m*n
    for x,row in zip(u,G):
        for y,m in zip(u,row):
            R[free(inv(x)+y)]-=m
            R[inv(x)]+=m
            R[y]+=m
            R[()]-=m
    out=Counter()
    for w,v in R.items():
        out[c[w]]+=v
    assert not any(out.values())
    cost=Fraction(sum(abs(v)*costs[w] for w,v in R.items()),den)
    print("coefficients after collection",len(out),"nonzero",sum(x!=0 for x in out.values()),
        "weighted cost",cost)
    assert cost<2**12
    return Fraction(a,b)


if __name__=='__main__':
    if not __debug__:
        raise ValueError("Use Python with assertions enabled.")
    c,k=partition()
    for name,lam in (("269",Fraction(269,1000)),("190",Fraction(19,100)),("005",Fraction(1,200))):
        assert check(D/('root'+name+'.tsv'),c,k)==lam
