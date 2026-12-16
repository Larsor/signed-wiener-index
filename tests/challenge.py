if not __debug__:
    raise SystemExit("Python optimization prohibited")

"""Independent checks. Run with assertions enabled. Only the Python standard library."""
from itertools import product
from collections import Counter,deque
from math import isqrt,comb
from fractions import Fraction
c=Counter()
def distances(n,edges):
 g=[{} for _ in range(n)]
 for u,v,w in edges:
  assert w in (-1,1) and u!=v and v not in g[u]
  g[u][v]=g[v][u]=w
 assert len(edges)==n-1
 X=[]
 for src in range(n):
  sums={src:0}; Q=deque([src])
  while Q:
   i=Q.popleft()
   for j,w in g[i].items():
    if j not in sums:
     sums[j]=sums[i]+w; Q.append(j)
  assert len(sums)==n
  X.append([sums[j] for j in range(n)])
 W=sum(abs(X[i][j]) for i in range(n) for j in range(i))
 assert 2*W==sum(abs(x) for row in X for x in row)
 return X,W
# A contains adjacent-to-leaf centers connected in a chain by subdividing each edge once.
# B contains the intermediate vertices, then leaves. No assumed relation to a minimizer.
def examine(groups,links):
 k=len(groups);assert len(links)==2*(k-1)
 edges=[]
 for i in range(k-1):
  edges.extend([(i,k+i,links[2*i]),(i+1,k+i,links[2*i+1])])
 L=sum(map(len,groups));b=k-1+L;n=k+b
 G=[];idx=2*k-1
 for v,signs in enumerate(groups):
  G.append(list(range(idx,idx+len(signs))))
  for s in signs:edges.append((v,idx,s));idx+=1
 X,W=distances(n,edges)
 B=range(k,n)
 D=sum(abs(X[u][z]) for u in B for z in B)
 assert 2*k*b+D<=2*W and n+1==L+2*k and L<=b
 total=0
 for v,group in enumerate(G):
  t=len(group);p=groups[v].count(1);h=t-p;o=b-t
  rect=sum(abs(X[u][z]) for u in group for z in B);total+=rect
  aux=0
  for z in B:
   x=X[v][z]
   col=0
   for u in group:
    val=abs(X[u][v]+x)
    assert val==abs(X[u][z])+2*(u==z)
    c['diagonal' if u==z else 'off diagonal']+=1
    col+=val
   assert col==p*abs(x+1)+h*abs(x-1)
   if z not in group:assert col>=2*min(p,h)
   aux+=col
  F=2*(p*p+h*h+o*min(p,h))
  assert aux==rect+2*t and F<=aux
  c['empty' if not t else 'join' if o==2*t else 'small' if o>2*t else 'large']+=1
  for r in range(1,b//12+1):
   assert 4*r*t<=F+2*r*r
 assert total<=D
 for r in range(1,b//12+1):
  assert 4*r*L<=D+2*L+2*k*r*r
  c['positive r']+=1
 c['trees']+=1
for b in (12,24,36):
 for sizes in [(b//3,b//3,b//3-2),(0,b-3,1),(b//3-1,b//3+1,b//3-2)]:
  for pos in product(*[sorted({0,t//2,t}) for t in sizes]):
   groups=[[1]*p+[-1]*(t-p) for p,t in zip(pos,sizes)]
   for links in product((-1,1),repeat=4):examine(groups,links)
print('group probes',c)
for n in range(1,66):
 r=isqrt(n-1)
 rows=[]
 for base in (r-1,r):
  for s in range(r+1):
   a=[base]*(r-s)+[base+1]*s
   if 1+r+sum(a)==n:rows.append(tuple(a))
 assert len(set(rows))==1
 a=rows[0]
 assert len(rows)==1+(n==1+r*r+r)
 for signs in product((-1,1),repeat=r):
  if abs(sum(signs))>1:continue
  E=[(0,i+1,w) for i,w in enumerate(signs)]
  for i,t in enumerate(a):
   for j in range(t):E.append((i+1,len(E)+1,-signs[i]))
  _,U=distances(n,E)
  assert U==r*(n-r)+2*sum(comb(x,2) for x in (*a,r//2,(r+1)//2))
  assert U<=2*r*n+2*n
  c['nice']+=1
 if n in [1,2,3,4,5,7,9,10,30,31,36,37,64,65]:print('n,tuple,U',n,a,U)
print('nice signed presentations',c['nice'])
# Explicit attempted falsifications of variants with one condition removed.
X,W=distances(2,[(0,1,-1)])
assert abs(X[1][0]+X[0][1])==2 and abs(X[1][1])==0
print('drop correction: one edge, D_v=0 and F=2')
p=h=1;o=0;r=2
assert 4*r*(p+h)>2*(p*p+h*h+o*min(p,h))+2*r*r
print('drop size guard: p=h=1, o=0, r=2; 16>12')
for r in (24,25,62,125,1000):
 for n in [r*r+1,(r+1)**2]:
  for k in range(1,6*r+1):
   b=n-k
   assert b>=12*r
   for L in (n+1-2*k,b):
    D=max(0,4*r*L-2*L-2*k*r*r)
    M=k*b+D//2
    assert 2*r*n<=M+61*n
    assert 2*r*n<=M+L+k*k+4*r*k-2*r+k*(r*r-n)
    c['combination']+=1
print('scalar combination probes',c['combination'])
for q in [*range(1,1001),10**80]:
 t=63*q+62
 assert isqrt(t*t-1)==t-1
 for n in (t*t+1,(t+1)**2,(t+1)**2+1):
  r=isqrt(n-1);M=(2*r-61)*n;U=(2*r+2)*n
  assert r>=t and q*U<q*M+M and q*M<q*U+M
  assert 0<=Fraction(U,M)-1<Fraction(1,q)
  c['precision']+=1
print('threshold probes',c['precision'])
print('PASS')
