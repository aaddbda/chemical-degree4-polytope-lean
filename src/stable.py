import json,csv,sys
from math import gcd
from fractions import Fraction as F
import PyNormaliz as N
N.NmzSetNumberOfNormalizThreads(1)
def common(k):
    end=35-5*k
    rows=[]
    for n in range(end-9,end+1):
        H=json.load(open(f'data/fast/{k}-{n}.json'))['H']
        rows.append({tuple(x//gcd(*a[:-1]) for x in a[:-1]):F(a[-1],gcd(*a[:-1])) for a in H})
    for x in sorted(set.intersection(*map(set,rows))):
        c=[r[x] for r in rows]
        if len(set(b-a for a,b in zip(c,c[1:])))==1:
            b=c[1]-c[0]
            yield [*x,b,c[-1]-end*b]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
if __name__=='__main__':
    R=json.load(open('data/fixed.json'))['V']
    with open(sys.argv[1],'w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('k m12 m13 m14 m22 m23 m24 m33 n constant minSlope'.split())
        for k in range(3):
            for row in common(k):
                assert all(v.denominator==1 for v in row)
                w.writerow([k,*row,min(dot(row,r[2:9]+[r[0]]) for r in R)])
