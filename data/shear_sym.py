#!/usr/bin/env python3
"""Exact reduction of the radius-two root Gram problem by signed permutations."""
from collections import Counter
from itertools import permutations, product
from shear_gap import ROOTS, gen, classes, free, inv, ALPH


def maps():
    for perm in permutations(range(3)):
        for flip in (1, -1):
            for a,b in product((1,-1),repeat=2):
                signs=(1,a,b)
                yield {
                    x:flip*(1 if x>0 else -1)*signs[i]*signs[j]*
                        (gen(perm[i],perm[j]) if flip>0 else gen(perm[j],perm[i]))
                    for x in ALPH for i,j in (ROOTS[abs(x)-1],)
                }


class Orbits:
    def __init__(self):
        c=self.c=classes()
        support=sorted(set(c.values()),key=lambda w:(len(w),w))
        a=sorted((w for w in support if 0<len(w)<=2),key=lambda w:(len(w),w))
        self.syms=syms=list(maps())
        def cast(s,w):
            return c[tuple(s[x] for x in w)]
        def equiv(w):
            return min((cast(s,w) for s in syms),key=lambda w:(len(w),w))
        self.orbs=sorted(set(map(equiv,a)),key=lambda w:(len(w),w))
        self.ids={w:self.orbs.index(equiv(w)) for w in a}
        self.basis=sorted(a,key=lambda w:self.ids[w])
        self.trans={w:[cast(s,w) for s in syms] for w in self.basis}
        self.wids={w:min(equiv(w),equiv(inv(w))) for w in support}
        self.pr=lambda i,j:self.wids[c[free(inv(i)+j)]]
        self.d1=d1=Counter()
        self.d2=d2=Counter()
        for i in ALPH:
            d1[self.wids[i,]]-=1
            d2[self.wids[i,]]-=24
            for j in ALPH:
                d2[self.pr((i,),(j,))]+=1
        d1[()]+=12
        d2[()]+=144
        assert sum(d1.values())==sum(d2.values())==0

    def gram(self, keep=None):
        b=[w for w in self.basis if keep is None or self.ids[w] in keep]
        self.used=b
        ids={}
        def pair(i,j):
            return min((min(p,q),max(p,q)) for p,q in zip(self.trans[i],self.trans[j]))
        mat=[]
        for i in b:
            row=[]
            for j in b:
                p=pair(i,j)
                row.append(ids.setdefault(p,len(ids)))
            mat.append(row)
        self.pairs=list(ids)
        self.mat=mat
        n=len(ids)
        eq={k:[0]*n for k in set(self.d1)|set(self.d2)}
        for i,row in zip(b,mat):
            for j,v in zip(b,row):
                eq.setdefault(self.pr(i,j),[0]*n)[v]+=1
                eq[self.wids[i]][v]-=1
                eq[self.wids[j]][v]-=1
                eq[()][v]+=1
        self.eq=eq
        return self

    def __str__(self):
        return str((len(self.used),len(self.pairs),len(self.eq)))


if __name__=='__main__':
    o=Orbits()
    print([(i,k,list(o.ids.values()).count(i)) for i,k in enumerate(o.orbs)])
    print(o.gram())
