import sys,csv,json
from stable import common,dot,N
from witness import counts
from pathlib import Path
from math import lcm,gcd
R=json.load(open('data/fixed.json'))['V']
assert lcm(*(r[0] for r in R))==360360
for k in range(3):
    start=26-5*k
    # All rows except m22 use the 22 shift at one seed order.
    # m22 itself uses two orders and shift (13,33).
    result=[]
    for idx,row in enumerate(common(k)):
        row=list(map(int,row))
        kind=2 if row[3]+row[7]==0 else 3
        if kind==3:assert row==[0,0,0,1,0,0,0,0,0]
        assert min(dot(row,r[2:9]+[r[0]]) for r in R)==0
        records=[]
        for n in ([max(start,17)] if kind==2 else [start,start+1]):
            V=json.load(open(f'data/fast/{k}-{n}.json'))['V']
            T=[v for v in V if dot(row,v[:7]+[n,1])==0 and counts(v)[kind]]
            assert N.Cone(cone=[v[:7]+[1] for v in T]).Rank()==7
            U=[v for v in V if counts(v)[kind]]
            assert N.Cone(cone=[v[:7]+[1] for v in U]).Rank()==8
            records.append([n,len(T),len(U)])
        result.append([idx,kind,records])
    print('k',k,'persistent facets >=',len(result),'for n >=',start)
    Path(sys.argv[1],f'lifts{k}.json').write_text(json.dumps(result)+'\n')
q=[v[0] for v in R]
print('upper bounds on residual order by ray for k=0')
for d in sorted(set(q)):
    a=q.copy();a.remove(d)
    print(d,77+d+sum(sorted((t*d//gcd(d,t) for t in a),reverse=True)[:7]))
