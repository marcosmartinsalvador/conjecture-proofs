"""Hill climbing for maps with many S-sets without a window; then how they are covered.  usage: climb.py seconds seed"""
from noturn import *
from tri import greedy
from blindS import fam
import math
def state(rng):
    n=rng.randint(10,26);m=rng.randint(6,12)
    P={p:(p*10/(m+1),0.) for p in range(1,m+1)};P[0]=(5.,-1000.)
    for v in range(m+1,m+1+n): P[v]=(rng.uniform(.3,9.7),rng.uniform(.1,6) if rng.random()<.6 else rng.uniform(.1,1.5))
    P[1]=(-30.,0.);P[m]=(40.,0.);P[m+1]=(5.,60.)
    ed=set(greedy(P,[v for v in P if v],m,rng))
    ed|={(1,m+1),(m,m+1)};ed={(a,b) for a,b in ed if not (b==m+1 and a<=m and a not in(1,m)) and not (a in(1,m) and b!=m+1)}
    pr={v:-.3*P[v][1]+rng.random()*3 for v in range(m+1,m+1+n)};pr[m+1]=-1e9
    off={e for e in ed if e[0]<=m and m+1!=e[1] and rng.random()<.5}
    return [P,ed,pr,off,m]
def mapof(S):
    P,ed0,pr,off,m=S;no=sorted(pr,key=pr.get);ed=ed0-off
    while 1:
        pos={0:0};pos.update({p:p for p in range(1,m+1)});pos.update({v:m+1+i for i,v in enumerate(no)});E={}
        for a,b in ed:
            if a in pos and b in pos:
                if pos[a]>pos[b]: a,b=b,a
                E[(a,b)]=(a,b)
        ind=collections.Counter(b for a,b in E.values());k=[v for v in no if ind[v]]
        if len(k)==len(no): break
        no=k
    for p in range(1,m+1): E[('S',p)]=(0,p)
    rot=collections.defaultdict(list)
    for e,(a,b) in E.items():
        for v,w in((a,b),(b,a)): rot[v].append((math.atan2(P[w][1]-P[v][1],P[w][0]-P[v][0]),e))
    return E,{v:[e for _,e in sorted(r,key=lambda z:-z[0])] for v,r in rot.items()},[0]+list(range(1,m+1))+no,m
def analyse(M):
    E,rot,order,m,I,F=fam(M);rev=I[7]
    S={v:F[v]&~F[rev[v][0]] for v in order if v>m and len(rev[v])==1};S={v:s for v,s in S.items() if s}
    W=windows(list(S.values())) if S else {}
    return E,rot,order,m,I,F,S,{v for v in S if W[S[v]][0]>=W[S[v]][1]}
def mutate(S,rng):
    P,ed,pr,off,m=S;pr=dict(pr);off=set(off)
    for _ in range(rng.choice([1,1,2,4])):
        if rng.random()<.6:
            v=rng.choice([v for v in pr if v!=m+1]);w=rng.choice([v for v in pr if v!=m+1]);pr[v]=pr[w]+rng.choice([-1,1])*1e-6*rng.random()
        else:
            e=rng.choice(sorted(ed));off^={e} if e[1]!=m+1 or e[0]>m else set()
    return [P,ed,pr,off,m]
def climb(rng,steps=300,stop=3):
    S=state(rng);b=0
    for i in range(steps):
        Q=mutate(S,rng);A=analyse(mapof(Q));k=len(A[7])
        if k>=b:
            S,b=Q,k
            if k: yield A
        if i>120 and b==0: return
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[]
    while time.time()-t0<T:
        C['starts']+=1;mx=0
        for A in climb(rng):
            E,rot,order,m,I,F,S,bl=A;q1,q2=I[2],I[5];mx=max(mx,len(bl))
            for v in bl:
                a=q1[v]
                while a in bl: a=q1[a]
                b=q2[v]
                while b in bl: b=q2[b]
                ok=S.get(a,0)|S.get(b,0)==S[v]
                C['covered by first non blind T, T-prime ancestors',ok]+=1
                C['covered by parents',S.get(q1[v],0)|S.get(q2[v],0)==S[v]]+=1
                if not ok: ex.append((len(order),v,a,b,sorted(E.values())))
        C['max blind',mx]+=1
    for k,v in sorted(C.items(),key=str): print(k,v)
    ex.sort(key=lambda z:z[0]);print(ex[:1])
