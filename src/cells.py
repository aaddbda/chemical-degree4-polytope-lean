"""Unbounded order. Coordinates x,y,z,a,b,c,d,e,f = N2,N3,N4,m22,m23,m24,m33,m34,m44."""
from itertools import product,combinations
from fractions import Fraction as F
import sys,math,json
import numpy as np
import PyNormaliz as N
N.NmzSetNumberOfNormalizThreads(1)
B=np.eye(10,dtype=np.int64)
x,y,z,a,b,c,d,e,f,t=B
count=[x,y,z]
pairs={(0,0):a,(0,1):b,(0,2):c,(1,1):d,(1,2):e,(2,2):f}
p=2*x-2*a-b-c
q=3*y-2*d-b-e
r=4*z-2*f-c-e
M=np.array([p,q,r,a,b,c,d,e,f])
order=x+y+z+p+q+r
def cell(s,k,n0):
    H=[*M,order-n0*t]
    E=[a+b+c+d+e+f-x-y-z-(k-1)*t]
    S=[i for i,j in enumerate(s) if j]
    for i,m in enumerate(s):
        (H if m==5 else E).append(count[i]-m*t)
    for (i,j),v in pairs.items():
        if i==j:
            if s[i]<5:H.append((s[i]*(s[i]-1)//2)*t-v)
        elif max(s[i],s[j])<5:H.append(s[i]*s[j]*t-v)
    def ex(U):
        return t+sum(v for (i,j),v in pairs.items() if i in U and j in U)-sum(count[i] for i in U)
    subs=[set(j) for r in range(1,len(S)) for j in combinations(S,r)]
    for L in range(1,len(S)+1):
        for sets in combinations(subs,L):
            if len(set.union(*sets))==sum(map(len,sets)):
                H.append(k*t-sum(map(ex,sets)))
    return N.Cone(inhom_inequalities=np.array(H).tolist(),inhom_equations=np.array(E).tolist())
if __name__=='__main__':
    from stable import common
    V=json.load(open('data/fixed.json'))['V']
    for k in [0,1,2]:
        n0=26-5*k
        raw=[]
        Z=[]
        for s in product(range(6),repeat=3):
            if not any(s): continue
            C=cell(s,k,n0)
            v=C.VerticesOfPolyhedron()
            if not v:continue
            rays=C.ExtremeRays()
            assert all([int(order@u),0,*(M@u).tolist()] in V for u in rays)
            mx=max(F(int(order@u),u[-1]) for u in v)
            g=C.ModuleGenerators()
            raw.append([list(s),str(mx),len(g),len(rays)])
            for u in g:
                assert u[-1]==1
                Z.append((M@u).tolist())
        print(k,len(raw),max(F(x[1]) for x in raw),len(Z),flush=True)
        y0=np.array([v[:7]+[sum(v)+1-k,1] for v in Z],dtype=np.int64)
        vals=y0@np.array(list(common(k)),dtype=np.int64).T
        assert (vals.min(0)==0).all()
        print('minima',vals.min(0),flush=True)
        json.dump(raw,open(f'{sys.argv[1]}/cells{k}.json','w'))
