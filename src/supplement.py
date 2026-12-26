import sys,subprocess,json
from stable import common
from math import gcd
from fractions import Fraction
def chart(a):
    # k=1. m34=6n-sum((W_i-6)m_i), m44=-5n+sum((W_i-7)m_i).
    W=[18,16,15,12,10,9,8]
    row=[a[i]-(w-6)*a[7]+(w-7)*a[8] for i,w in enumerate(W)]
    g=gcd(*row)
    return (*[x//g for x in row],Fraction(6*a[7]-5*a[8],g),0)
H=json.load(open('data/fixed.json'))['H']
assert set(map(chart,H.values()))==set(map(tuple,common(1)))
print('14 unicyclic persistent rows = 14 limiting facets')
count=0
for n in range(3,17):
    for k in range(0,2+min(n,n*(n-3)//2)):
        rows=subprocess.check_output([sys.argv[1],str(n),str(k)])
        out=subprocess.check_output([sys.argv[2],str(n),str(k)],input=rows)
        assert int(out.split()[2])==rows.count(b'\n')>0
        count+=1
print('small global parameter pairs checked with second enumerator',count)
