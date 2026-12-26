"""Check all listed halfspaces on all points and reconstruct the rays from H."""
import sys
from concurrent.futures import ProcessPoolExecutor
from hulls import jobs,points
import numpy as np
import PyNormaliz as N
import json
def check(job):
    k,n=job
    N.NmzSetNumberOfNormalizThreads(1)
    h=json.load(open(f'data/fast/{k}-{n}.json'))
    pts=points(sys.argv[1],n,k)
    A=np.array([p[:7]+[1] for p in pts],dtype=np.int64)
    assert int(abs(A).max())<=40
    for key in ['H','E']:
        if not h[key]:continue
        B=np.array(h[key],dtype=np.int64)
        assert int(abs(B).max())<10**13
        for j in range(0,len(pts),3000):
            Z=A[j:j+3000]@B.T
            assert Z.min()>=0 and (key=='H' or Z.max()==0)
    assert set(map(tuple,h['V']))<=set(map(tuple,pts))
    chart=[p[:7]+[1] for p in h['V']]
    C=N.Cone(inequalities=h['H']+[[0]*7+[1]],equations=h['E'])
    assert sorted(C.ExtremeRays())==sorted(chart) and not C.MaximalSubspace()
    assert C.Rank()==h['dim']+1
    if h['dim']>0:
        assert len(h['H'])==len(C.SupportHyperplanes())
        # Tight vertex span has rank dim. Prove a nonzero minor modulo 65537.
        assert len(set(map(tuple,h['H'])))==len(h['H'])
        M=np.array(chart,dtype=np.int64)
        for b in h['H']:
            R=M[(M@b)==0].copy()%65537
            r=0
            for col in range(8):
                if r==len(R):break
                ids=np.flatnonzero(R[r:,col])
                if not len(ids):continue
                i=r+ids[0]
                R[[r,i]]=R[[i,r]]
                R[r+1:]=(R[r+1:]*R[r,col]-R[r+1:,col,None]*R[r])%65537
                r+=1
            assert r==h['dim']
    return k,n,len(pts),len(chart),len(h['H'])
if __name__=='__main__':
    with ProcessPoolExecutor(max_workers=2) as pool:
        for a in pool.map(check,jobs()):print(*a,flush=True)
