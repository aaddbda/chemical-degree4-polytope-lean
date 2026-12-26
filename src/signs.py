"""Integer enclosures in u=1/(lambda+2) and t=sqrt(lambda+2). No floating signs."""
import json,sys,math
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from hulls import points
from witness import counts,pairs,witness,IJ
import networkx as nx
from itertools import combinations_with_replacement
D=2**160
def add(*terms):
    return tuple(sum(a*b[i] for a,b in terms) for i in range(9))
def diff(v,w):return add((1,v),(-1,w))
def root(a):
    assert a>=0
    z=math.isqrt(a)
    return z,z+int(z*z!=a)
@lru_cache(None)
def box(t,mode):
    if mode=='t':
        return [root((i-j)**2*D**2+i*j*t*t) for i,j in IJ]
    vr=[root((i*j*D+(i-j)**2*t)*D) for i,j in IJ]
    if mode=='u':return vr
    # (sqrt(ij+(i-j)^2 u) - (i+j)/2)/(u-1/4), extended continuously
    return [((i-j)**2*D**2//(h+(i+j)*D//2),
            -(-((i-j)**2*D**2)//(l+(i+j)*D//2))) for (l,h),(i,j) in zip(vr,IJ)]
def lo(v,a,b,mode):
    A=box(a,mode);B=box(b,mode)
    if mode=='r': A,B=B,A
    return sum(z*(x[0] if z>0 else y[1]) for z,x,y in zip(v,A,B))
def certify(v,a=D//4,b=D,mode='u',depth=0):
    if mode=='u' and not depth and a==D//4 and not sum(z*(i+j) for z,(i,j) in zip(v,IJ)):mode='r'
    if lo(v,a,b,mode)>0:return 1
    assert depth<32,(v,a/D,b/D,mode)
    m=(a+b)//2
    return certify(v,a,m,mode,depth+1)+certify(v,m,b,mode,depth+1)
def maximum(n,s):
    h,d=divmod(n+2*s,3)
    x,y=int(d==1),int(d==2)
    return [0,0,2*h+y-2*s,0,0,2*x,0,3*y,h+s-d]
def minimum(n,s):
    if s==-1:return [2,0,0,n-3,0,0,0,0,0]
    if s==0:return [0,0,0,n,0,0,0,0,0]
    if 2*s<=n:
        x=n-2*s
        q=0 if not x else (4 if s==1 else 2)
        return [0,0,0,x-q//2,q,0,3*s-q//2,0,0]
    a,b=2*n-2*s,2*s-n
    q=0 if a==0 else max(2,a*(4-a),b*(5-b))
    return [0,0,0,0,0,0,(3*a-q)//2,q,(4*b-q)//2]
def small(binary):
    exceptions=[]
    checks=boxes=0
    for n in range(3,17):
        for s in range(-1,min(n,n*(n-3)//2)+1):
            pts=points(binary,n,s+1)
            w=maximum(n,s)
            if w not in pts:
                assert (n+2*s)//3<5
                w=max(pts,key=lambda v:lo(v,D//2,D//2,'u'))
                exceptions.append([n,s+1,w,len(pts)])
            z=minimum(n,s)
            assert z in pts
            for p in pts:
                if p!=w:boxes+=certify(diff(w,p))
                if p!=z:boxes+=certify(diff(p,z))
            checks+=2*(len(pts)-1)
    print('n<=16, all feasible k:',len(exceptions),'exceptions,',checks,'strict comparisons,',boxes,'boxes')
    return exceptions
def analytic():
    W={10*i+j:tuple(int((i,j)==a) for a in IJ) for i,j in IJ}
    def P(i,j):return add((1,W[10*i+4]),(1,W[10*j+4]),(-1,W[10*i+j]),(-1,W[44]))
    U=add((2,W[14]),(4,W[44]),(-6,W[24])) # 3U
    V=add((1,W[14]),(8,W[44]),(-9,W[34])) # 3V
    a,b,c=P(2,2),P(2,3),P(3,3)
    g=add((1,U),(-1,V),(-3,P(1,3)),(6,a),(-6,b))
    for name,v in [('3U',U),('3(2V-U)',add((2,V),(-1,U))),('3(2U-V)',add((2,U),(-1,V))),
                   ('3(V-g)',diff(V,g)),('a-b',diff(a,b)),('a+c-2b',add((1,a),(1,c),(-2,b))),
                   ('P12+P23-P13',add((1,P(1,2)),(1,b),(-1,P(1,3))))]:
        print(name,'positive boxes:',certify(v))
    for i,j in IJ:
        if j<4:certify(P(i,j))
def core(p):
    g=nx.complete_graph(4)
    nx.add_path(g,[0]+list(range(4,p+4))+[1])
    A=B=None
    table=set()
    for x,y in combinations_with_replacement(range(p+5),2):
        if x==p+4:continue
        h=g.copy();h.add_edges_from([(x,p+4),(y,p+5)])
        if max(dict(h.degree()).values())>4:continue
        assert set(nx.k_core(h,2))==set(g)
        m=tuple(pairs(h));table.add(m)
        if x==y==5:A=m
        if (x,y)==(2,3):B=m
    assert diff(A,B)==(0,0,0,-2,0,2,1,4,-5)
    for v in table-{A,B}:certify(diff(B,v))
    print('core p=',p,'types',len(table))
    return dict(A=A,B=B,all=sorted(table))
def envelope():
    pts=json.load(open('data/fixed.json'))['V']
    def cmp(i,j):
        n,_,*v=pts[i-1];m,_,*w=pts[j-1]
        return add((m,v),(-n,w))
    # 6 vs 3: use monotonicity after dividing by t; isolate in t.
    a=0;b=2*D;v=cmp(6,3)
    while b-a>16:
        m=(a+b)//2
        if lo(v,m,m,'t')>0:a=m
        else:b=m
    assert lo(v,a,a,'t')>0 and lo(cmp(3,6),b,b,'t')>0
    for j in range(1,24):
        if j not in (6,3):
            certify(cmp(6,j),0,b,'t')
            certify(cmp(3,j),a,2*D,'t')
        if j!=1:certify(cmp(j,1),0,2*D,'t')
    print('asymptotic crossing lambda approx',float(Q(a*a,D*D)-2))
    return [a,b,D]
if __name__=='__main__':
    analytic()
    out=dict(exceptions=small(sys.argv[1]),cores={p:core(p) for p in range(3,9)},t_bracket=envelope())
    Path(sys.argv[2]).write_text(json.dumps(out,indent=1)+'\n')
