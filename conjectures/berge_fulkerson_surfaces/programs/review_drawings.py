# All drawings in the sense of SurfaceDrawing (walks through corners), against all embeddings by rotation + signs, counted by Euler characteristic.
from itertools import product, combinations
from collections import Counter
def check_def(adj,walks):
    seen=Counter()
    for w in walks:
        L=len(w)
        assert L>0
        for i in range(L):
            assert w[(i+1)%L] in adj[w[i]] and w[i-1]!=w[(i+1)%L]
            seen[(w[i],frozenset((w[i-1],w[(i+1)%L])))]+=1
    need={(v,frozenset(p)) for v in adj for p in combinations(adj[v],2)}
    return set(seen)==need and all(x==1 for x in seen.values())
def walks_from_links(adj,edges,choice):
    link={}
    for (u,v),c in zip(edges,choice):
        a=[x for x in adj[u] if x!=v]; b=[x for x in adj[v] if x!=u]
        if c: b=b[::-1]
        for x,y in zip(a,b): link[(u,x,v)]=y; link[(v,y,u)]=x     # ... x u v y ...
    corners={(v,frozenset(p)) for v in adj for p in combinations(adj[v],2)}; W=[]
    while corners:
        v,p=next(iter(corners)); p=sorted(p); a,b=p[0],p[1]; w=[]; s=(a,v,b)
        while True:
            x,u,y=s; w.append(u); corners.discard((u,frozenset((x,y)))); s=(u,y,link[(u,x,y)])
            if s==(a,v,b): break
        W.append(w)
    return W
def faces_rot(adj,edges,rot,sign):   # usual face tracing: rotation at each vertex, sign on each edge
    seen=set(); n=0
    nxt=lambda v,u,o:(rot[v][(rot[v].index(u)+o)%3])
    for u in adj:
        for v in adj[u]:
            for o in (1,-1):
                if (u,v,o) in seen: continue
                n+=1; s=(u,v,o)
                while s not in seen:
                    seen.add(s); a,b,t=s; t=t*sign[frozenset((a,b))]; c=nxt(b,a,t); s=(b,c,t)
    assert n%2==0; return n//2                                    # each face is met in both directions
def tree(adj):
    r=next(iter(adj)); T=set(); S={r}; st=[r]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in S: S.add(y); T.add(frozenset((x,y))); st.append(y)
    return T
G={'K4':[(a,b) for a in range(4) for b in range(a)],'K33':[(a,b+3) for a in range(3) for b in range(3)],
'prism':[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],
'cube':[(a,a^(1<<i)) for a in range(8) for i in range(3) if a<a^(1<<i)],
'Petersen':[(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)]}
for name,E in G.items():
    adj={}
    for a,b in E: adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    V=len(adj); A=Counter()
    for ch in product((0,1),repeat=len(E)):
        W=walks_from_links(adj,E,ch); assert check_def(adj,W) and sum(map(len,W))==3*V; A[V-len(E)+len(W)]+=1
    T=tree(adj); cot=[frozenset(e) for e in E if frozenset(e) not in T]; B=Counter()
    vs=list(adj)
    for r in product((0,1),repeat=V):
        rot={v:(adj[v] if x else adj[v][::-1]) for v,x in zip(vs,r)}
        for s in product((1,-1),repeat=len(cot)):
            sg={e:1 for e in T}; sg.update(zip(cot,s)); B[V-len(E)+faces_rot(adj,E,rot,sg)]+=1
    print(name,'drawings by Euler characteristic',dict(sorted(A.items(),reverse=True)),'usual embeddings / 2 the same:',{k:v//2 for k,v in B.items()}==dict(A),flush=True)
