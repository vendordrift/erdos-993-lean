import random,sys,time
from t import indpoly,unimodal
def score(p):
    n=len(p); pm=[0]*n; sm=[0]*n; m=0
    for i in range(n): m=max(m,p[i]); pm[i]=m
    m=0
    for i in range(n-1,-1,-1): m=max(m,p[i]); sm[i]=m
    s=10.0
    for j in range(1,n-1):
        d=min(pm[j-1],sm[j+1])
        s=min(s,p[j]/d)
    return s   # >=1 for unimodal; lower = closer to violating (valley depth)
def rand_tree(n):
    adj=[[] for _ in range(n)]
    for v in range(1,n):
        u=random.randrange(v); adj[u].append(v); adj[v].append(u)
    return adj
def mutate(adj):
    n=len(adj); a=[list(x) for x in adj]
    leaves=[v for v in range(n) if len(a[v])==1]
    l=random.choice(leaves); p=a[l][0]; a[p].remove(l); a[l]=[]
    cand=[v for v in range(n) if v!=l]; q=random.choice(cand)
    a[q].append(l); a[l].append(q); return a
random.seed(int(sys.argv[2])); T=time.time(); best_all=9; N=0
n=int(sys.argv[1])
while time.time()-T<float(sys.argv[3]):
    cur=rand_tree(n); cs=score(indpoly(cur))
    for it in range(1500):
        c2=mutate(cur); p=indpoly(c2); N+=1
        if not unimodal(p): print("COUNTEREXAMPLE",c2,p); sys.exit()
        s=score(p)
        if s<=cs or random.random()<0.02: cur,cs=c2,s
        best_all=min(best_all,cs)
print("n",n,"trees evaluated",N,"min valley ratio seen",round(best_all,4))
