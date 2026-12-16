if not __debug__:
    raise SystemExit("Python optimization prohibited")

from itertools import product
from math import isqrt,comb
from fractions import Fraction
from collections import Counter
C=Counter()
for p,q in product(range(51),repeat=2):
 for x in range(-100,101):
  assert p*abs(x+1)+q*abs(x-1)>=2*min(p,q)
  C['weighted']+=1
 t=p+q
 for o in {0,1,max(0,2*t-1),2*t,2*t+1,3*t,1000}:
  F=2*(p*p+q*q+o*min(p,q))
  if o>=2*t: assert F>=2*t*t
  for r in range((t+o)//12+1):
   assert 4*r*t<=F+2*r*r
   C['small incl empty' if o>=2*t else 'large']+=1
   if o==2*t:C['join']+=1
   if 12*r==t+o:C['big equality']+=1
print(C)
# Prune by monotonicity. For fixed n,r,k,L the smallest admissible D and then m are worst.
for r in [0,1,2,3,4,6,12,23,24,25,63,125]:
 for n in {r*r+1,r*r+2,(r+1)**2,2*(r+1)**2}:
  for k in range(min(n,6*r)+1):
   b=n-k
   for L in range(max(n+1-2*k,0),b+1):
    D=max(0,4*r*L-2*L-2*k*r*r)
    m=k*b+(D+1)//2
    assert 2*r*n<=m+61*n
    C['combine']+=1
def value(r,t):
 base=r-1 if t<=r else r
 s=t if t<=r else t-r
 L=base*r+s
 return r*(1+L)+2*((r-s)*comb(base,2)+s*comb(base+1,2)+comb(r//2,2)+comb((r+1)//2,2))
for n in range(1,1000001):
 r=isqrt(n-1);a=0 if r==0 else value(r,n-1-r*r)
 assert a<=2*r*n+2*n
 C['upper']+=1
 if r>=24:
  for k in {0,1,6*r,6*r+1,n//2,4*r+4}:
   b=n-k
   if k<=b and k*b<=a: assert k<=6*r and b>=12*r
   C['part probes']+=1
for q in [*range(1001),10**100]:
 t=63*q+62
 assert isqrt(t*t-1)==t-1
 for n in [t*t+1,t*t+2,(t+1)**2,(t+1)**2+1,t**4]:
  r=isqrt(n-1);assert r>=t
  b=(2*r-61)*n;a=(2*r+2)*n
  assert q*a<q*b+b and q*b<q*a+b
  if q:assert abs(Fraction(a,b)-1)<Fraction(1,q)
  C['threshold']+=1
print(C)
# Counterexamples to alterations, not to submitted implications.
print('without diagonal correction: one leaf vs itself: raw=2 box=0')
p=q=1;o=0;r=2
assert 4*r*(p+q)>2*(p*p+q*q+o*min(p,q))+2*r*r
print('without 12r guard: r=2 p=q=1 o=0 local 16>12; without outside count recoverLoss 8>4')
r=62;q=1;n=r*r+1;b=(2*r-61)*n;a=(2*r+2)*n
assert q*a==q*b+b
print('weaken hr to r=62,q=1: endpoint bounds allow equality',a,b)
print('PASS')
