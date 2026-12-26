"""Independent constructive test. Vertices start at zero. Output edges in lexicographic order."""
from collections import Counter
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import networkx as nx
import json,gzip,sys
from hulls import jobs,points
IJ=list(combinations_with_replacement(range(1,5),2))[1:]
Q=IJ[3:]
def counts(p):
    a,b,c,d,e,f,g,h,i=p
    ls=[a+b+c,a+2*d+e+f,b+e+2*g+h,c+f+h+2*i]
    assert all(v%j==0 for j,v in enumerate(ls,1))
    return {j:v//j for j,v in enumerate(ls,1)}
def pairs(g):
    cnt=Counter(tuple(sorted((g.degree(x),g.degree(y)))) for x,y in g.edges())
    return [cnt[q] for q in IJ]
def submasks(D):
    return [tuple(U) for r in (1,2,3) for U in combinations(D,r)]
def witness(p):
    N=counts(p); n=sum(N.values()); D=[i for i in (2,3,4) if N[i]]
    T=Counter();left=dict(zip(Q,p[3:]))
    # Greedy maximal vector subject to the forest bounds
    room={U:sum(N[i] for i in U)-1 for U in submasks(D)}
    for i,j in Q:
        if left[i,j]:
            sets=[U for U in room if i in U and j in U]
            r=min(left[i,j],*(room[U] for U in sets))
            for U in sets: room[U]-=r
            T[i,j]+=r;left[i,j]-=r
    assert sum(T.values())==n-N[1]-1
    G=nx.empty_graph(n); vs={};t=0
    for i in range(1,5): vs[i]=list(range(t,t+N[i]));t+=N[i]
    A={i:list(vs[i]) for i in D}
    while any(len(A[i])>=2 for i in D):
        i=next(i for i in D if len(A[i])>=2)
        W=set(D)
        for U,r in room.items():
            if not r and i in U:W.intersection_update(U)
        j=next(j for j in sorted(W) if T[tuple(sorted((i,j)))])
        q=tuple(sorted((i,j)));T[q]-=1
        for U in room:
            if i in U and j not in U: room[U]-=1
        v=A[i].pop()
        G.add_edge(v,A[j][0])
    for (i,j),m in T.items():
        if m:
            assert m==1 and i!=j
            G.add_edge(A[i][0],A[j][0])
    for (i,j),m in left.items():
        for _ in range(m):
            x,y=next((x,y) for x in vs[i] for y in vs[j] if x!=y and not G.has_edge(x,y))
            G.add_edge(x,y)
    t=0
    for i,r in zip((2,3,4),p):
        for _ in range(r):
            G.add_edge(t,vs[i][0]);t+=1
    for i in D:
        while True:
            x=max(vs[i],key=G.degree);y=min(vs[i],key=G.degree)
            if G.degree(x)<=i: break
            assert G.degree(y)<i
            z0=nx.shortest_path(G,x,y)[1]
            z=next(z for z in G[x] if z!=z0 and z!=y and not G.has_edge(y,z))
            G.remove_edge(x,z);G.add_edge(y,z)
    assert nx.is_connected(G) and not nx.number_of_selfloops(G)
    assert pairs(G)==p and max(dict(G.degree()).values())<=4
    return sorted(tuple(sorted(e)) for e in G.edges())
def small(binary):
    d={}
    for g in nx.graph_atlas_g():
        if len(g)<3 or not nx.is_connected(g) or max(dict(g.degree()).values())>4:continue
        d.setdefault((len(g),g.number_of_edges()-len(g)+1),set()).add(tuple(pairs(g)))
    for n in range(3,8):
        for k in range(n+2):
            assert d.get((n,k),set())==set(map(tuple,points(binary,n,k)))
    for n in range(3,16):
        tree={tuple(pairs(g)) for g in nx.nonisomorphic_trees(n) if max(dict(g.degree()).values())<=4}
        assert tree==set(map(tuple,points(binary,n,0)))
    print('atlas n=3..7 all k, nonisomorphic trees n=3..15 OK')
if __name__=='__main__':
    small(sys.argv[1])
    total=0
    with gzip.GzipFile(filename='',fileobj=open(sys.argv[2],'wb'),mode='wb',mtime=0) as f:
        for k,n in jobs():
            for p in json.load(open(f'data/fast/{k}-{n}.json'))['V']:
                es=witness(p);assert len(es)==n+k-1 and sum(counts(p).values())==n
                f.write((json.dumps([k,n,p,es],separators=(',',':'))+'\n').encode())
                total+=1
    print('verified explicit graphs for',total,'vertices')
