"""Independent finite counts for the logical-block bound. Use python3 without -O."""
from itertools import combinations,product
from math import comb as c,isqrt
from collections import defaultdict
from pathlib import Path
import re,json
if not __debug__: raise SystemExit('Enable assertions.')
def rep(x,y):
    d=x^y
    m=(1<<d.bit_length())-(d&-d)
    return (x&m,y&m)
E=[(0,1),(0,2),(0,4),(0,3),(1,2),(0,6),(2,4),(0,5),(0,7),(1,4),(1,6),(2,5),(2,7),(3,4),(3,6)]
g=defaultdict(list)
for x,y in combinations(range(8),2):g[x&y,x|y].append((x,y))
masks={sum(1<<i for i in {E.index(rep(x,y)) for x,y in combinations(sorted(a+b),2)}) for v in g.values() for a,b in combinations(v,2)}
assert masks==set(json.loads(re.search(r'def masks : List Nat := (\[.*?\])',Path('Boxes.lean').read_text())[1]))
def count(z):return sum(all((x&h) not in [0,h] for h in masks) for x in range(z,32768,128))
assert list(map(count,[100,108,116,124,30,62,94,126]))==[0,161,161,113,24,72,72,0]
assert min(a*b*d*e*f+(4-a)*(4-b)*(4-d)*(4-e)*(4-f) for a,b,d,e,f in product(range(1,4),repeat=5))==36
N=2**52
m=161*72
X=sum(c(52,i) for i in range(6))
F=sum(c(52,i)*c(i,j)*c(52-i,h)*2**i for i in range(11) for j in range(i+1) for h in range(6-max(j,i-j)))
assert (m,X,F)==(11592,2893164,5273810097681516)
z,D=439100593590,2**96
assert 224*X>248*83*m
assert 830000*X*(D+166*N*z)*(m*F*D+N*X*X*z)<(224*X-248*83*m)**2*N*D*D
a,d=36*z,2*4**5*D
H,C,P=18561470109888,254669393561640,5869938599463350479633165680760
t=154554225747658512544102747268448256
M=H+2*(1+isqrt(t**3-1))
V,J,U=(c(1407,i) for i in [280,265,259])
R,T,A,B=c(1142,15),c(1148,21),c(1407,15),c(1407,21)
K=isqrt(isqrt(J))
assert J*R==V*c(280,15) and U*T==V*c(280,21)
assert d*(T*U*(J*(3*K*H+A*M))+J*R*K*C*(2*U+(B*P)**3))<a*K*J*R*U*T
W=7245394367067951431785485260862116283318330435043080
assert (2*W+1000)*V**2<2**2189 and W+2<2**183 and V>2**232
print('PASS three-axis records, mask sum, eligibility, incidence and final budget')
