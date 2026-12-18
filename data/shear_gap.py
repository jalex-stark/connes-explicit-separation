#!/usr/bin/env python3
"""An integer-checkable spectral gap for any group satisfying the shear relations.

No numerical packages are used by the checker. Word classes are proved using
only elementary relations. No decision procedure for the group is assumed.
"""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path
from fractions import Fraction

D = Path(__file__).resolve().parent
ROOTS = tuple(permutations(range(3), 2))
ALPH = [s*i for i in range(1,7) for s in (1,-1)]


def inv(w):
    return tuple(-x for x in reversed(w))


def free(w):
    out = []
    for x in w:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def gen(i, j):
    return 1 + ROOTS.index((i,j))


def relations():
    for i,j,k in permutations(range(3)):
        x, y, z = gen(i,j), gen(j,k), gen(i,k)
        for a,b in ((x,z),(y,z)):
            yield (a,b,-a,-b)
        for m,n in product((1,-1), repeat=2):
            yield (m*x,n*y,-m*x,-n*y,-m*n*z)


def ball(radius):
    out = [()]
    for n in range(1, radius+1):
        out.extend([w+(x,) for w in out if len(w)==n-1 for x in ALPH if not w or w[-1]!=-x])
    return out


def classes(radius=4):
    words = ball(radius)
    idx = {w:i for i,w in enumerate(words)}
    parent = list(range(len(words)))
    def find(i):
        while parent[i]!=i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    def merge(a,b):
        i, j = find(a), find(b)
        if i == j:
            return False
        parent[max(i,j)] = min(i,j)
        return True
    # A split of a cyclic shift of a relator proves an equality of two words.
    for w in relations():
        for k in range(len(w)):
            v = w[k:]+w[:k]
            for j in range(len(v)+1):
                if max(j,len(v)-j) <= radius:
                    merge(idx[v[:j]], idx[inv(v[j:])])
    # Close under left/right multiplication inside the ball and inversion.
    change = True
    while change:
        change = False
        for i,w in enumerate(words):
            r = find(i)
            if r == i:
                continue
            v = words[r]
            change |= merge(idx[inv(w)],idx[inv(v)])
            for x in ALPH:
                for a,b in ((w+(x,),v+(x,)),((x,)+w,(x,)+v)):
                    a,b = free(a),free(b)
                    if len(a)<=radius and len(b)<=radius:
                        change |= merge(idx[a],idx[b])
    return {w:words[find(i)] for i,w in enumerate(words)}


def table():
    c=classes()
    support = sorted(set(c.values()),key=lambda w:(len(w),w))
    basis = [w for w in support if len(w)<=2]
    ix = {w:i for i,w in enumerate(support)}
    def times(u,v):
        return ix[c[free(u+v)]]
    sq = [[times(inv(a),b) for b in basis] for a in basis]
    lap = {():12,**{(s,):-1 for s in ALPH}}
    d1, d2 = [0]*len(support), [0]*len(support)
    for u,x in lap.items():
        d1[ix[u]]+=x
        for v,y in lap.items():
            d2[times(u,v)]+=x*y
    return support, basis, sq, d1, d2


def check():
    source=D/'shear_gap.tsv'
    header,*rows=source.read_text().splitlines()
    a,b,scale=map(int,header.split())
    assert (a,b,scale)==(1,5,2**32)
    H=[list(map(int,r.split())) for r in rows]
    support,basis,sq,d1,d2=table()
    assert len(basis)==len(H)==121 and len(support)==6145
    assert all(len(r)==len(basis) and sum(r)==0 for r in H)
    assert sum(d1)==sum(d2)==0
    print("SHA-256",sha256(source.read_bytes()).hexdigest())
    print("Class lengths",sorted(Counter(map(len,support)).items()))
    print("Basis and integer rows",len(basis),len(H))
    # Denominator b * scale^2. Columns of H are indexed by basis words.
    den=b*scale*scale
    res=[(b*y-a*x)*scale*scale for x,y in zip(d1,d2)]
    cols=list(zip(*H))
    for i,u in enumerate(cols):
        for j,v in enumerate(cols):
            res[sq[i][j]]-=b*sum(x*y for x,y in zip(u,v))
    assert sum(res)==0
    r=Fraction(sum(abs(x) for x in res),den)
    cert=Fraction(a,b)-8*r
    print("Exact l1 residual",r,"< 1/100000")
    print("Certified gap (1/5 - 8*l1)",cert,"> 19/100")
    assert r<Fraction(1,100000) and cert>Fraction(19,100)
    return cert


if __name__=="__main__":
    check()
