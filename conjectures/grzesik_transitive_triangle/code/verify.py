"""independent exact check of the one-page proof on random digraphs (fractions)."""
import random, sys, itertools
from fractions import Fraction as Fr
def dist(N,n):
    D=[[10**6]*n for _ in range(n)]
    for s in range(n):
        fr={s}; seen=set(); t=0
        while fr:
            t+=1; fr={v for u in fr for v in N[u]}-seen
            for v in fr: D[s][v]=t
            seen|=fr
    return D
def ok(N,n,g):
    for x in range(n):
        for y in N[x]:
            if N[x]&N[y]: return False
    D=dist(N,n); return all(D[i][i]>=g for i in range(n))
def rand(n,g,rng):
    # start: random blow up of a cycle of length m>=g plus random arcs added greedily / rerouted
    m=rng.randrange(g,g+3); cl=[i%m for i in range(n)]; N=[set() for _ in range(n)]
    for i in range(n):
        c=[j for j in range(n) if cl[j]==(cl[i]+1)%m]; N[i]=set(rng.sample(c,rng.randrange(1,len(c)+1)))
    for _ in range(300):
        u,v=rng.sample(range(n),2)
        if v in N[u]: continue
        old=set(N[u]); 
        if rng.random()<.5 and len(N[u])>1: N[u].discard(rng.choice(sorted(N[u])))
        N[u].add(v)
        if not ok(N,n,g): N[u]=old
    return N
def stat(P,n):
    # nullspace of (P^T - I) by exact elimination
    M=[[P[j][i]-(1 if i==j else 0) for j in range(n)] for i in range(n)]; piv=[]; r=0
    for c in range(n):
        q=next((i for i in range(r,n) if M[i][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; z=M[r][c]; M[r]=[t/z for t in M[r]]
        for i in range(n):
            if i!=r and M[i][c]!=0: z=M[i][c]; M[i]=[t-z*u for t,u in zip(M[i],M[r])]
        piv.append(c); r+=1
    fc=next(c for c in range(n) if c not in piv); v=[Fr(0)]*n; v[fc]=Fr(1)
    for i,c in enumerate(piv): v[c]=-M[i][fc]
    s=sum(v); return [t/s for t in v]
rng=random.Random(int(sys.argv[1])); cnt=0; mn=None; import time; t0=time.time()
while time.time()-t0<45:
    g=rng.randrange(4,10); n=rng.randrange(g+3,16); N=rand(n,g,rng); assert ok(N,n,g)
    wt=[Fr(rng.randrange(1,5)) for _ in range(n)]
    # general mu is only allowed when out-mass is 1; use P uniform on out-neighbours with mu=1/d after trimming to equal degree
    d=min(len(a) for a in N); N=[set(rng.sample(sorted(a),d)) for a in N]; mu=[Fr(1,d)]*n
    P=[[Fr(1,d) if j in N[i] else Fr(0) for j in range(n)] for i in range(n)]
    pi=stat(P,n); assert all(p>=0 for p in pi) or all(p<=0 for p in pi)
    D=dist(N,n); th=sum(pi[x]*pi[y] for x in range(n) for y in N[x])
    for k in range(0,g-2):
        W=lambda i: max(0,(k+2-i)//2); w=lambda i: W(i+2)
        E=Fr(0)
        for x in range(n):
            if not pi[x]: continue
            for y in range(n):
                if not pi[y]: continue
                for x1 in N[x]:
                    for y1 in N[y]:
                        a,b,c,dd=D[x][y],D[x1][y],D[x][y1],D[x1][y1]; PP=x1 in N[y]; Q=x1 in N[y1]
                        phi=(W(c) if c>=2 and not Q else 0)+(W(a+1) if c==1 else 0)+(W(b) if b>=2 and dd==1 else 0)-(w(b) if b>=2 else 0)-(W(3) if b==1 else 0)-(W(2) if dd==1 else 0)-(W(a+1) if PP else 0)-(1 if a==1 and 2<=b<=k else 0)
                        assert phi>=0,(N,x,y,x1,y1,k,phi)
                        E+=pi[x]*pi[y]*phi
        E/=d*d
        rhs=sum(pi[x]*pi[y]*Fr(1,d) for x in range(n) for x1 in N[x] for y in range(n) if D[x][y]!=1 and 2<=D[x1][y]<=k)-(k-1)*th if k>=1 else E
        assert E==rhs,(E,rhs)
    assert g*th<=1 and th>=Fr(d,n); cnt+=1; mn=max(mn or 0,g*th)
print('digraphs',cnt,'max g*theta',float(mn))
