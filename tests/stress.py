if not __debug__:
    raise SystemExit("Python optimization prohibited")

"""Independent bounded checks of the statements. Python integers, no floating point."""
from itertools import product,combinations
from math import isqrt,comb
from collections import Counter
from heapq import heapify,heappop,heappush
def tree(n,w):
 deg=[1]*n
 for v in w:deg[v]+=1
 h=[i for i in range(n) if deg[i]==1];heapify(h)
 edges=[]
 for v in w:
  edges.append((heappop(h),v));deg[v]-=1
  if deg[v]==1:heappush(h,v)
 return edges+[tuple(h)]
def check(n,edges,signs,roots):
 global stats
 G=[{} for _ in range(n)]
 for (u,v),s in zip(edges,signs):
  G[u][v]=G[v][u]=s
 X=[];H=[]
 for u in range(n):
  x=[None]*n;h=[None]*n;todo=[(u,-1,0,0)]
  while todo:
   v,t,a,d=todo.pop()
   assert x[v] is None
   x[v]=a;h[v]=d
   todo.extend((i,v,a+s,d+1) for i,s in G[v].items() if i!=t)
  X.append(x);H.append(h)
 W=sum(abs(X[i][j]) for i,j in combinations(range(n),2))
 assert 2*W==sum(abs(x) for row in X for x in row)
 for i,j in edges:
  for z in roots:assert abs(H[z][i]-H[z][j])==1
 assert all(X[i][j]==X[j][i] and (X[i][j]-H[i][j])%2==0 for i,j in combinations(range(n),2))
 for color in [0,1]:
  A=[i for i,d in enumerate(H[0]) if d%2==color];B=[i for i in range(n) if i not in A]
  k,b=len(A),len(B)
  assert all(abs(X[i][j])>=1 for i in A for j in B)
  assert sum(len(G[i]) for i in B)==n-1
  D=sum(abs(X[i][j]) for i in B for j in B)
  assert 2*k*b+D<=2*W
  seen=set();boxes=0
  for v in A:
   l=[u for u in G[v] if len(G[u])==1]
   assert set(l)<=set(B) and not seen.intersection(l)
   seen.update(l)
   p=sum(G[u][v]>0 for u in l);q=len(l)-p;o=b-len(l)
   box=sum(abs(X[u][z]) for u in l for z in B);boxes+=box
   charge=sum(abs(G[u][v]+X[v][z]) for u in l for z in B)
   assert charge==box+2*len(l)
   assert 2*(p*p+q*q+o*min(p,q))<=charge
   stats['empty' if not l else 'small' if 2*len(l)<=o else 'large']+=1
  L=len(seen)
  assert n+1<=L+2*k and L<=b and boxes<=D
  for r in range(b//12+1):
   assert 4*r*L<=D+2*L+2*k*r*r
   stats['positive r']+=int(r>0)
 return W
stats=Counter()
for n in range(2,7):
 count=0;costs=Counter()
 for w in product(range(n),repeat=n-2):
  e=tree(n,w)
  for s in product((-1,1),repeat=n-1):
   costs[check(n,e,s,range(n))]+=1;count+=1
 print('n',n,'signed labelled',count,'minimum',min(costs),'attainers',costs[min(costs)])
print('exhaustive',stats)
# Two centers in same part connected through a degree-two vertex.
stats.clear()
for b in (12,24,36,48,72):
 for a in sorted({0,1,b//3-1,b//3,b//3+1,b//2,b-1}):
  e=[(0,2),(1,2)]+[(int(i>=a),3+i) for i in range(b-1)]
  for p in sorted({0,a//2,a}):
   for q in sorted({0,(b-1-a)//2,b-1-a}):
    for x,y in product([-1,1],repeat=2):
     check(b+2,e,[x,y]+[1]*p+[-1]*(a-p)+[1]*q+[-1]*(b-1-a-q),[0,1,2])
print('two centers',stats)
