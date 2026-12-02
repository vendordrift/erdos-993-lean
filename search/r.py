import random
from t import indpoly, unimodal
random.seed(1); bad=0; N=0
def prufer(n):
    s=[random.randrange(n) for _ in range(n-2)]; deg=[1]*n
    for x in s: deg[x]+=1
    adj=[[] for _ in range(n)]; import heapq
    h=[i for i in range(n) if deg[i]==1]; heapq.heapify(h)
    for x in s:
        l=heapq.heappop(h); adj[l].append(x); adj[x].append(l); deg[x]-=1
        if deg[x]==1: heapq.heappush(h,x)
    a=heapq.heappop(h); b=heapq.heappop(h); adj[a].append(b); adj[b].append(a); return adj
def skew(n):  # random recursive attach with preferential/low-degree bias: spiders, brooms, caterpillars
    adj=[[] for _ in range(n)]; k=random.choice([1,2,3,5,8])
    for v in range(1,n):
        u=random.randrange(max(0,v-k),v) if random.random()<.6 else random.randrange(v)
        adj[u].append(v); adj[v].append(u)
    return adj
for it in range(60000):
    n=random.randint(25,80) if it%3 else random.randint(80,160)
    adj=(prufer if it%2 else skew)(n); N+=1
    if not unimodal(indpoly(adj)): bad+=1; print("COUNTEREXAMPLE",adj)
print("random trees",N,"bad",bad)
