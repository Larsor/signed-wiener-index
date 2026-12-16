if not __debug__:
    raise SystemExit("Python optimization prohibited")

"""Independent small checks. Only the prescribed construction is sampled above n=4."""
from itertools import combinations, product
from math import comb, isqrt

def index(n, edges, signs):
    assert len(edges) == len(signs) == n-1
    adj = [[] for _ in range(n)]
    for (u,v),s in zip(edges, signs):
        assert s in (-1,1)
        adj[u].append((v,s))
        adj[v].append((u,s))
    distances = {}
    for start in range(n):
        seen = set()
        stack = [(start, -1, 0)]
        while stack:
            v,parent,total = stack.pop()
            assert v not in seen
            seen.add(v)
            distances[start,v] = abs(total)
            stack.extend((w,v,total+s) for w,s in adj[v] if w != parent)
        assert len(seen) == n
    assert all(distances[u,v] == distances[v,u] for u,v in distances)
    pairs = list(combinations(range(n),2))
    assert len(pairs) == comb(n,2)
    value = sum(distances[p] for p in pairs)
    assert 2*value == sum(distances.values())
    return value

for signs, expected in [([-1],1),([1,1],4),([1,-1],2),([1,-1,1],4),([-1,1,-1,1],6)]:
    edges = [(i,i+1) for i in range(len(signs))]
    w = index(len(edges)+1,edges,signs)
    assert w == expected
    print('path', signs, 'W', w)

for n,expected in [(1,0),(2,1),(3,2),(4,4)]:
    values = []
    trees = 0
    for edges in combinations(combinations(range(n),2),n-1):
        reached = {0}
        for _ in range(n):
            for u,v in edges:
                if u in reached or v in reached:
                    reached.update((u,v))
        if len(reached) != n:
            continue
        trees += 1
        for signs in product((-1,1),repeat=n-1):
            values.append(index(n,edges,signs))
    assert min(values) == expected
    print('order',n,'trees',trees,'signed',len(values),'minimum',min(values),'attainers',values.count(expected))

def check(a):
    k = len(a)
    n = 1+k+sum(a)
    values = []
    for root in product((-1,1),repeat=k):
        if abs(sum(root)) > 1:
            continue
        edges = [(0,i+1) for i in range(k)]
        signs = list(root)
        for i,count in enumerate(a):
            for _ in range(count):
                edges.append((i+1,len(edges)+1))
                signs.append(-root[i])
        values.append(index(n,edges,signs))
    expected = 2*sum(comb(x,2) for x in a)+2*(comb(k//2,2)+comb(k-k//2,2))+k*(1+sum(a))
    assert set(values) == {expected}
    print('order',n,'counts',a,'nice signings',len(values),'W',expected)

for n in [1,2,3,4,5,6,7,8,9,10,13,16,26,30,31,36,37]:
    k = isqrt(n-1)
    rows = set()
    for base in (k-1,k):
        for s in range(k+1):
            a = (base,)*(k-s)+(base+1,)*s
            if 1+k+sum(a) == n:
                rows.add(a)
    assert len(rows) == 1
    check(rows.pop())
print('Separate order-30 example outside Definition 3')
check((3,4,4,4,4,4))
