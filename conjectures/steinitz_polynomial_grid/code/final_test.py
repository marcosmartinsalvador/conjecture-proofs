"""The final form of the method (PROOF.md): only tripod cuts, integer masses m, weights m(Q)^2/(mu+mu'), every other edge weight 1.
usage: final_test.py families sizes [seed0 seed1]"""
import sys, math, itertools
from collections import defaultdict
from families import fam
from hierarchy_test import orient, areas, Tri
from schnyder_test import wood
import flint
def run(F0,name,verbose=True):
    F=orient([f for f in F0 if set(f)!={0,1,2}]); n=max(max(f) for f in F)+1; T=Tri(n,F); out=wood(T)
    I=range(3,n)
    def P(i,v):
        p=[v]
        while p[-1]>2: p.append(out[p[-1]][i])
        assert p[-1]==i; return p
    path={(i,v):P(i,v) for v in I for i in range(3)}
    # sectors: flood fill of faces
    S={}
    for v in I:
        cut={frozenset(e) for i in range(3) for e in zip(path[i,v],path[i,v][1:])}; L=set().union(*[path[i,v] for i in range(3)])
        for i in range(3):
            j,k=[c for c in range(3) if c!=i]; seed=T.nx.get((j,k)) or T.nx.get((k,j)); st=[seed[0]]; A={seed[0]}
            while st:
                a,b,c=F[st.pop()]
                for x,y in((a,b),(b,c),(c,a)):
                    g=T.nx.get((y,x))
                    if g and frozenset((x,y)) not in cut and g[0] not in A: A.add(g[0]); st.append(g[0])
            S[i,v]=frozenset(w for f in A for w in F[f] if w not in L)
        assert sum(len(S[i,v]) for i in range(3))+len(L)-3==n-3                 # partition
    for v in I:
        for i in range(3):
            for u in S[i,v]: assert S[i,u]<=S[i,v] and u not in S[i,u]         # nesting
    dep={0:0,1:0,2:0}; cen={}; leg={}
    def dec(X,d,thr,dead):
        if not X: return
        if thr is None or len(X)<=thr: thr=len(X)//2; dead=set()
        best=None
        for v in X:
            for i in range(3):
                if len(X&S[i,v])>thr:
                    assert i not in dead
                    if best is None or len(X&S[i,v])<best[0]: best=(len(X&S[i,v]),v,i)
        if best: v=best[1]; dd=dead|{best[2]}
        else: v=min(X,key=lambda v:max(len(X&S[i,v]) for i in range(3))); dd=dead
        for i in range(3):
            p=path[i,v]; s=1
            while p[s] in X: s+=1
            assert not set(p[s:])&X; leg[v,i]=p[:s+1]
            for y in p[:s]: dep[y]=d; cen[y]=v
        for i in range(3):
            Y=X&S[i,v]; dec(Y,d+1,thr if len(Y)>thr else None,dd)
    dec(frozenset(I),1,None,set()); D=max(dep.values()); assert set(cen)==set(I)
    adj=defaultdict(set)
    for f in F:
        for x in f: adj[x]|=set(f)-{x}
    ends={v:[leg[v,i][-1] for i in range(3)] for v in I if cen[v]==v}
    for v in ends: assert len(set(ends[v]))==3 and all(dep[x]<dep[v] for x in ends[v])
    m={}
    byend=defaultdict(list)
    for y in I:
        for e in ends[cen[y]]: byend[e].append(y)
    for x in sorted(I,key=lambda x:-dep[x]): m[x]=1+len(adj[x])+sum(m[y] for y in byend[x])
    mQ={v:sum(m[y] for y in I if cen[y]==v) for v in ends}; M=max(mQ.values())
    cond={frozenset((x,y)):flint.fmpq(1) for x in adj for y in adj[x] if x>2 or y>2}
    for (v,i),p in leg.items():
        for t,(x,y) in enumerate(zip(p,p[1:])):
            a=mQ[v] if t==0 else m[x]; b=mQ[v] if t==len(p)-2 else m[y]
            cond[frozenset((x,y))]=flint.fmpq(mQ[v]**2,a+b)
    Ls=[set(p) for p in leg.values()]
    for f in F: assert not any(set(f)<=L for L in Ls)
    a=areas(T,cond,prec=400); assert all(x>0 for x in a); lg=math.log(n)
    vals=[float(flint.arb(c).log().mid()) for c in cond.values()]
    r=(D/math.log2(n),-min(float(x.log().mid()) for x in a)/lg,(max(vals)-min(vals))/lg,math.log(M)/lg)
    if verbose: print(f"{name:7s} n={n:4d} depth={D:2d} ({r[0]:.2f} log2 n)  area n^-{r[1]:.2f}  weights n^{r[2]:.2f}  mass n^{r[3]:.2f}",flush=True)
    return r
if __name__=='__main__':
    names=sys.argv[1].split(','); sizes=[int(x) for x in sys.argv[2].split(',')]
    if len(sys.argv)>3:
        R=[run(fam(a,n,s),a,False) for a in names for n in sizes for s in range(int(sys.argv[3]),int(sys.argv[4]))]
        print(len(R),'triangulations ok; worst depth/log2 n, area, weight, mass exponents:',[round(max(x[i] for x in R),2) for i in range(4)])
    else:
        for a in names:
            for n in sizes: run(fam(a,n),a)
