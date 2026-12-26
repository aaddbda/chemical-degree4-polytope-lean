from itertools import combinations_with_replacement
from fractions import Fraction as F
from math import gcd,lcm
import json,PyNormaliz as N
import sys
from pathlib import Path
N.NmzSetNumberOfNormalizThreads(2)
IJ=list(combinations_with_replacement(range(1,5),2))[1:]
W=[12//i+12//j for i,j in IJ]
K=[12-w for w in W]
def prim(a):
    den=lcm(*(x.denominator for x in a))
    b=[int(x*den) for x in a]
    g=gcd(*b) or 1
    return [x//g for x in b]
def subtract(a,b):return prim([F(u,12)-int(i in b and j in b)+F(i in b,i)+F(j in b,j) for u,(i,j) in zip(a,IJ)])
def model(fixed):
    rows={str(i)+str(j):[int(x==y) for y in IJ] for x,(i,j) in zip(IJ,IJ)}
    for mask in range(1,7):
        S={i for i in range(2,5) if mask>>(i-2)&1}
        rows['S'+''.join(map(str,sorted(S)))]=subtract(K,S)
    if not fixed: rows['k']=K
    E=[K] if fixed else []
    C=N.Cone(inequalities=list(rows.values()),equations=E)
    R=C.ExtremeRays()
    def rank(v):return N.Cone(cone=v).Rank() if v else 0
    dims={name:rank([v for v in R if sum(x*y for x,y in zip(row,v))==0]) for name,row in rows.items()}
    H={s:a for s,a in rows.items() if dims[s]==C.Rank()-1}
    assert len(H)==len(C.SupportHyperplanes())
    vals=[]
    for v in R:
        scale=lcm(*(F(sum(a*((i==h)+(j==h)) for a,(i,j) in zip(v,IJ)),h).denominator for h in range(1,5)))
        m=[x*scale for x in v]
        n=sum(x*y for x,y in zip(W,m))//12
        vals.append([n,sum(m)-n]+m)
    print('fixed',fixed,'dimension',C.Rank()-1,'#H',len(H),'#V',len(R),'ranks',dims)
    vals.sort()
    for i,v in enumerate(vals,1):print(i,*v)
    return dict(H=H,E=E,V=vals)
if __name__=='__main__':
    for fixed,name in [(True,'fixed'),(False,'all')]:
        open(Path(sys.argv[1],name+'.json'),'w').write(json.dumps(model(fixed),indent=1)+'\n')
