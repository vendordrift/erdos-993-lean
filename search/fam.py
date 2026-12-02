import itertools,sys
from t import indpoly,unimodal
def build(edges,n):
    adj=[[] for _ in range(n)]
    for a,b in edges: adj[a].append(b); adj[b].append(a)
    return adj
cnt={'cat':0,'spider':0,'bush':0}; bad=0
# caterpillars: spine length s (3..11), leaf counts 0..6 each
for s in range(2,7):
    for L in itertools.product(range(0,6),repeat=s):
        if L>L[::-1]: continue
        e=[(i,i+1) for i in range(s-1)]; n=s
        for i,c in enumerate(L):
            for _ in range(c): e.append((i,n)); n+=1
        cnt['cat']+=1
        if not unimodal(indpoly(build(e,n))): bad+=1; print("CE cat",L)
# spiders: legs lengths partition, up to 6 legs, each leg length<=14 (nondecreasing)
for k in range(3,7):
    for legs in itertools.combinations_with_replacement(range(1,15),k):
        e=[];n=1
        for l in legs:
            prev=0
            for _ in range(l): e.append((prev,n)); prev=n; n+=1
        cnt['spider']+=1
        if not unimodal(indpoly(build(e,n))): bad+=1; print("CE spider",legs)
# bushes: root with children each a star K_{1,a} center (a leaves), a<=12, up to 5 children, plus optional pendant leaves
for k in range(2,6):
    for A in itertools.combinations_with_replacement(range(0,13),k):
        for extra in (0,1,3,8):
            e=[];n=1
            for a in A:
                c=n; n+=1; e.append((0,c))
                for _ in range(a): e.append((c,n)); n+=1
            for _ in range(extra): e.append((0,n)); n+=1
            cnt['bush']+=1
            if not unimodal(indpoly(build(e,n))): bad+=1; print("CE bush",A,extra)
print(cnt,"bad",bad)
