"""Independent H -> V via all possible bases. Integers only, no polyhedral library."""
import math,json
from itertools import combinations
from pathlib import Path
from fractions import Fraction as F
from witness import witness,counts,IJ
from limit import W,K
import sys
def dot(v,w):return sum(x*y for x,y in zip(v,w))
def canon(v):
    d=math.lcm(*(x.denominator for x in v))
    a=[int(x*d) for x in v]
    g=math.gcd(*a) or 1
    return [x//g for x in a]
def reduce(A):
    # integer row echelon form
    piv=[];B=list(map(list,A))
    for j in range(9):
        i=len(piv)
        r=next((u for u in range(i,len(B)) if B[u][j]),None)
        if r is None:continue
        B[r],B[i]=B[i],B[r]
        for u in range(i+1,len(B)):
            if B[u][j]:
                B[u]=[x*B[i][j]-y*B[u][j] for x,y in zip(B[u],B[i])]
        piv.append(j)
    return piv,B
def support_eq(R,row):
    return [v for v in R if dot(v,row)==0]
def check(name):
    j=json.load(open('data/'+name+'.json'))
    fixed=name=='fixed'
    assert j['E']==([K] if fixed else [])
    h=j['H']
    # Independently reconstruct the nonnegative rows and all five nontrivial cuts.
    expect={}
    for pair in IJ:expect['%d%d'%pair]=[int(pair==x) for x in IJ]
    for S in [(3,),(4,),(2,3),(2,4),(3,4)]:
        T=set([2,3,4])-set(S)
        expect['S'+''.join(map(str,S))]=canon([int(i>=2 and (i in T or j in T))-F(i in T,i)-F(j in T,j) for i,j in IJ])
    if not fixed:expect['k']=K
    assert h==expect
    H=list(h.values());E=j['E'];d=8-len(E);R=set()
    for sub in combinations(H,d):
        piv,B=reduce(E+list(sub))
        if len(piv)<8:continue
        v=[F(int(i not in piv)) for i in range(9)]
        for i in reversed(range(8)):
            v[piv[i]]=-dot(B[i],v)/B[i][piv[i]]
        if not all(x>=0 for x in v):continue
        z=canon(v)
        if all(dot(z,row)>=0 for row in H):
            assert all(dot(z,e)==0 for e in E)
            R.add(tuple(z))
    assert len(reduce(R)[0])==d+1
    for row in H:assert len(reduce(support_eq(R,row))[0])==d
    assert len(j['V'])==len(R)==len({tuple(canon(x[2:])) for x in j['V']}&R)
    for n,b,*m in j['V']:
        N=counts(m)
        assert n==sum(N.values())==sum(m)-b and dot(m,W)==12*n
        assert math.gcd(*m,*N.values())==1
    print(name,'exact bases checked',math.comb(len(H),d),'dimension',d,'facets',len(H),'extreme points',len(R))
    return j['V']
if __name__=='__main__':
    V=check('fixed'); U=check('all')
    assert V==[v for v in U if not v[1]]
    assert math.lcm(*(v[0] for v in V))==360360
    # Each unicyclic ray at triple size, and all other rays at fivefold size.
    Z=[]
    for n,b,*m in U:
        r=3 if b==0 else 5
        p=[x*r for x in m]
        es=witness(p)
        assert len(es)==r*(n+b)
        Z.append([r*n,1+r*b,p,es])
    Path(sys.argv[1]).write_text(json.dumps(Z)+'\n')
    print('28 sample realizations OK')
