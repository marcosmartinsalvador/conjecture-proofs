"""PROOF.md, C1 to C3: from (AX) to the comparisons, on the families Z, B1, B2 of ax.py (and their mirror images) with random laminar arms.
Every claim is an assert; `truth` counts the pairs (x,b) tested.   usage: arms.py seconds seed"""
from ax import *
INF=10**9
def arms(ports,rng):
    """random laminar arms: a random subset structure by a stack; returns f (ports at 100*i) and points b"""
    f={};P=sorted(ports);hi=P[-1]+100 if P else 0
    def go(i,end,d):                      # ports from index i on that are < end
        while i<len(P) and P[i]<end:
            k=rng.choice([0,0,1,2,3,5,9]);j=min(len(P),i+1+k)
            e=min(end-1,(P[j]-2 if j<len(P) else hi))-rng.choice([0,0,7,20]);f[P[i]]=e;i=go(i+1,e,d+1)
        return i
    go(0,hi+50,0);return f
def split(fam,rho):
    """fam: dict node -> frozenset of ports with (AX).  Right parts and left parts with inherited gaps."""
    N=[(x,S) for x,S in fam.items() if S];s={};t={}
    for n,Q in N:
        a=-1;b=INF
        for x,S in N:
            for e in Q-S:
                lo=[p for p in S if p<e];hi=[p for p in S if p>e]
                if lo and hi: a=max(a,max(lo));b=min(b,min(hi))
        assert a<b;s[n]=a;t[n]=b
    R={n:frozenset(e for e in Q if e>s[n]) for n,Q in N};L={n:frozenset(e for e in Q if e<t[n]) for n,Q in N}
    for n,Q in N: assert R[n]|L[n]==Q
    gr={n:max(s[y] for y in R if R[y]>=R[n])+1 for n in R if R[n]};gl={n:min(t[y] for y in L if L[y]>=L[n])-1 for n in L if L[n]}
    R={n:R[n] for n in gr};L={n:L[n] for n in gl}
    for y in R:
        for x in R:
            for q in R[y]-R[x]:
                for e in R[x]:
                    if gr[y]<e<q: assert not gr[x]<gr[y] and not max(R[x])>q
    for y in L:
        for x in L:
            for q in L[y]-L[x]:
                for e in L[x]:
                    if q<e<gl[y]: assert not gl[x]>gl[y] and not min(L[x])<q
    return R,gr,L,gl
def colour(E,bad):
    col={}
    for e in E: col[e]=min(c for c in range(99) if all(col.get(u)!=c for u in bad[e]))
    return col
def right(R,g,f,bs,C):
    E=sorted({e for S in R.values() for e in S});l={e:min(g[n] for n in R if e in R[n]) for e in E}
    N={e:max([min(q for q in S if q>f[e]) for S in R.values() if e in S and max(S)>f[e]],default=-1) for e in E}
    bad={e:set() for e in E}
    for e in E:
        for h in E:
            if e<h and l[h]<f[e]<h<N[e]: bad[e].add(h);bad[h].add(e);assert e<l[h]
    col=colour(E,bad);C['colours',max(col.values(),default=-1)+1]+=1
    lam={x:min(g[n] for n in R if R[n]>=R[x]) for x in R}
    for i in set(col.values()):
        Ei=[e for e in E if col[e]==i]
        def key(z):
            c=max([e for e in Ei if e<z<f[e]],default=None)
            return ((key(l[c])+(-c,)) if c is not None else ())+(z,)
        K={b:key(b) for b in bs}
        for x,S in R.items():
            kx=key(lam[x])+(-min(S),INF)
            for b in bs:
                if min(S)<b<max(S): T=any(e<b<f[e] and col[e]==i for e in S);assert T==(K[b]<kx);C['right',T]+=1
def left(L,g,f,bs,C):
    big={x:min([e for e in S if f[e]>g[x]],default=INF) for x,S in L.items()};P={x:frozenset(e for e in S if e<big[x]) for x,S in L.items()};P={x:S for x,S in P.items() if S}
    E=sorted({e for S in P.values() for e in S});G={e:max(g[x] for x in P if e in P[x]) for e in E};f=dict(f);f[None]=INF
    jump={};Jp={};sh={}
    for e in E:
        c=[d for d in E if d<e<f[d] and jump[d]];c=Jp[e]=max(c,default=None);I=[g[x] for x in P if e in P[x] and (c is None or c<g[x]<f[c])];jump[e]=bool(I);sh[e]=max(I,default=None)
    free={e:G[e]>f[Jp[e]] for e in E};JJ=[c for c in E if jump[c]]
    def chain(z): return [c for c in JJ if c<z<f[c]]
    def k1(z,end):
        ch=[None]+chain(z);w=[]
        for j,c in enumerate(ch):
            if j: w.append(c)
            if j==len(ch)-1 and end: w.append(z)
            else: w.append(max([e for e in E if Jp[e]==c and free[e] and e<z<f[e]],default=-1))
        return w
    def k2(c): return [v for d in (chain(c)+[c] if c is not None else []) for v in (sh[d],d)]
    K1={b:k1(b,False)+[INF] for b in bs};K2={b:[v for d in chain(b) for v in (sh[d],d)] for b in bs}
    for x,S in P.items():
        q,r=min(S),max(S);c=Jp[q];case2=c is not None and g[x]>f[c];o=Jp[c] if case2 else c
        if case2: assert f[c]<g[x]<=sh[c]
        FC=max([f[e] for e in S if case2 and e<f[c]],default=-1);kx=k2(o)+[g[x]];kq=k1(q,True)
        for b in bs:
            if q<b<r:
                T=any(e<b<f[e] for e in S)
                if case2 and b<f[c]: V=b<FC and kq<K1[b]
                else: V=kx<K2[b]
                if T!=V: print({x:(sorted(Q),g[x]) for x,Q in P.items()},{e:f[e] for e in E},'x',x,'b',b,T,V,'c',c,case2,jump,sh);raise SystemExit
                C['left',2 if case2 and b<f[c] else 1,T]+=1
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        M=analyse(tri(rng,rng.randint(6,26),rng.randint(6,14),rng.random()<.8,rng.choice([1,.9,.7]),rng.choice([1,.6,.3,.2]),rng.choice([0,.2,.5,1])))
        Z,B1,B2,Dd,rho,_=sets(M);C['maps']+=1;m=M[3]
        for P in (Z,B1,B2):
            for mir in (0,1):
                fam={x:frozenset(100*(m+1-e if mir else e) for e in bits(S)) for x,S in P.items()}
                R,gr,L,gl=split(fam,None);ports={e for S in fam.values() for e in S}
                if len(ports)<3: continue
                for _ in range(3):
                    f=arms([100*e for e in range(1,m+1)],rng);bs=[100*e+k for e in range(1,m+1) for k in(30,60,75,85,90,95)];bs=[b for b in bs if b not in f.values()]
                    right(R,gr,f,bs,C);left(L,gl,f,bs,C)
    for k,v in sorted(C.items(),key=str): print(k,v)
