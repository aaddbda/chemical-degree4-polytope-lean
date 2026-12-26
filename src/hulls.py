import PyNormaliz as N
import numpy as np
from pathlib import Path
import json,subprocess,sys,time,itertools,csv
N.NmzSetNumberOfNormalizThreads(2)
def points(binary,n,k):
    return [list(map(int,s.split())) for s in subprocess.check_output([binary,str(n),str(k)]).splitlines()]
def hull(pts):
    # use the first seven coordinates for the affine chart; m34,m44 are uniquely determined
    D={tuple(p[:7]+[1]):p for p in pts}
    assert len(D)==len(pts)>0
    A=np.array(list(D),dtype=np.int64)
    if len(A)<300:
        c=N.Cone(cone=list(D))
    else:
        # Seed by integer supports. Every point is checked, grow until no violation.
        assert abs(A).max()<=1000
        rng=np.random.default_rng(1234)
        ids=set()
        for _ in range(10):
            B=A@rng.integers(-100,101,(8,32),dtype=np.int64)
            ids.update(B.argmax(0))
        while True:
            c=N.Cone(cone=A[sorted(ids)].tolist())
            if c.Rank()!=8:
                c=N.Cone(cone=list(D));break
            G=np.array(c.SupportHyperplanes(),dtype=np.int64)
            assert int(abs(G).max())<10**13
            new=set()
            for u in range(0,len(A),3000):
                B=A[u:u+3000]@G.T
                new.update(u+B.argmin(0)[B.min(0)<0])
            if not new:break
            assert new.isdisjoint(ids)
            ids.update(new)
    V=c.ExtremeRays()
    H=c.SupportHyperplanes(); E=c.Equations()
    assert all(x[-1]==1 for x in V)
    if c.Rank()==1: H=[]
    return dict(dim=c.Rank()-1,V=sorted(D[tuple(v)] for v in V),H=sorted(H),E=sorted(E))
def jobs():
    yield 3,21
    for n in range(4,36):
        for k in range(3):
            if n<=35-5*k: yield k,n
if __name__=='__main__':
    binary,d=sys.argv[1:3]
    out=Path(d);out.mkdir(exist_ok=True)
    with open(out/'counts.csv','w') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow('k n count dimension vertices facets'.split())
        for k,n in jobs():
            t=time.time();pts=points(binary,n,k)
            h=hull(pts)
            row=[k,n,len(pts),h['dim'],len(h['V']),len(h['H'])]
            print(*row,round(time.time()-t,3),flush=True);w.writerow(row);f.flush()
            (out/f'{k}-{n}.json').write_text(json.dumps(h,separators=(',',':'))+'\n')
