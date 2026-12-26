"""Exact BID extrema. Squarefree radical coordinates plus separation by integer enclosures."""
import sys,math,csv,json
from fractions import Fraction as F
from hulls import jobs
from witness import IJ
D=1<<144
def root(a):
    a=F(a)
    x=a.numerator*a.denominator; d=1
    for i in range(2,math.isqrt(x)+1):
        while x%(i*i)==0:x//=i*i;d*=i
    return F(d,a.denominator),x
def indices(i,j):
    p=i*j;s=i+j;t=i*i+j*j
    return {'SO':root(t),'EU':root(t+p),'Elliptic':root(s*s*t),'Randic':root(F(1,p)),
            'M1':(s,1),'M2':(p,1),'F':(t,1),'ABC':root(F(s-2,p)),'GA':root(F(4*p,s*s)),
            'Albertson':(j-i,1),'AZI':(F(p,s-2)**3,1),'Harmonic':(F(2,s),1),
            'ISI':(F(p,s),1),'SC':root(F(1,s))}
weights=[indices(i,j) for i,j in IJ]
def ranks(key):
    p=[w[key] for w in weights]
    den=math.lcm(*(a.denominator for a,d in p))
    sr=sorted(set(r for _,r in p))
    Z=[(int(a*den),sr.index(r)) for a,r in p]
    rt=[math.isqrt(r*D*D) for r in sr]
    def rank(v):
        n,m=v
        q=[0]*len(sr)
        for (a,j),x in zip(Z,m):q[j]+=a*x
        lo=sum(x*y for x,y in zip(q,rt))
        return tuple(F(x,n*den) for x in q),F(lo,n),F(lo+sum(q),n)
    def both(V):
        Q=[rank(v) for v in V]
        for best in (min,max):
            i=best(range(len(V)),key=lambda i:Q[i][1]); v,l,h=Q[i]
            win=[]
            for j,(w,a,b) in enumerate(Q):
                if w==v:win.append(j+1)
                else:assert (h<a if best==min else l>b)
            yield ' '.join(map(str,win)),'+'.join(f'{x}*sqrt({d})' for x,d in zip(v,sr) if x) or '0'
    return both
def cases():
    for name in ['fixed','all']:
        yield name,'',[(v[0],v[2:]) for v in json.load(open(f'data/{name}.json'))['V']]
    for k,n in jobs():
        yield k,n,[(1,v) for v in json.load(open(f'data/fast/{k}-{n}.json'))['V']]
if __name__=='__main__':
    with open(sys.argv[1],'w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('k n index min_ids min_exact max_ids max_exact'.split())
        for k,n,V in cases():
            for key in weights[0]:
                a,b=ranks(key)(V)
                if k=='fixed':print(key,a[0],b[0])
                w.writerow([k,n,key,*a,*b])
