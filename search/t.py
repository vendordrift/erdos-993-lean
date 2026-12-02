import sys, random
def indpoly(adj, root=0):
    n=len(adj); order=[]; par=[-1]*n; st=[root]; seen=[False]*n; seen[root]=True
    while st:
        u=st.pop(); order.append(u)
        for v in adj[u]:
            if not seen[v]: seen[v]=True; par[v]=u; st.append(v)
    inc=[None]*n; exc=[None]*n
    def mul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return r
    def add(a,b):
        m=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(m)]
    for u in reversed(order):
        e=[1]; i_=[1]
        for v in adj[u]:
            if v==par[u]: continue
            e=mul(e,add(inc[v],exc[v])); i_=mul(i_,exc[v])
        exc[u]=e; inc[u]=[0]+i_
    return add(inc[root],exc[root])
def unimodal(p):
    i=0
    while i+1<len(p) and p[i]<=p[i+1]: i+=1
    while i+1<len(p) and p[i]>=p[i+1]: i+=1
    return i==len(p)-1
if __name__=="__main__":
    import networkx as nx
    for n in range(2,int(sys.argv[1])+1):
        c=0;bad=0
        for T in nx.nonisomorphic_trees(n):
            adj=[list(T[v]) for v in range(n)]
            c+=1
            if not unimodal(indpoly(adj)): bad+=1; print("COUNTEREXAMPLE",list(T.edges())); 
        print(n,c,bad,flush=True)
