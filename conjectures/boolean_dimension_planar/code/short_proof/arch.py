"""Set level: R(v) = ports that v reaches in a line form. Tests: (ARCH); windows s(v) < t(v); how many nodes with a window cover a node without one.
usage: arch.py seconds seed"""
import random,sys,time,collections,itertools
sys.path.insert(0,'..')
from worlds import rand_inst
from nasty import rand_deep
INF=10**6
def sets(G):
    R={e:{e} for e in range(1,G['m']+1)}
    for v in sorted(G['out']):
        if v>G['m']:
            R[v]=set().union(*[R[w] for w in G['out'][v]]) if G['out'][v] else set()
    N=[v for v in R if v>G['m'] and R[v]]
    return R,N
def windows(R,N):
    s={};t={}
    for n in N:
        s[n]=-INF;t[n]=INF
        for x in N:
            lo,hi=min(R[x]),max(R[x])
            for e in R[n]-R[x]:
                if lo<e<hi:
                    s[n]=max(s[n],max(p for p in R[x] if p<e));t[n]=min(t[n],min(p for p in R[x] if p>e))
    return s,t
def gen(rng):
    if rng.random()<.5: return rand_deep(rng.randint(3,12),rng.randint(6,40),rng,rng.choice([.05,.2,.4]),rng.choice([1,1.3,2,4]),rng.choice([1,1.2,2,5]))
    return rand_inst(rng.randint(3,12),rng.randint(4,30),rng)
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=None
    while time.time()-t0<T:
        G=gen(rng);R,N=sets(G);C['maps']+=1
        for x in N:
            P=sorted(R[x])
            for a,b in zip(P,P[1:]):
                for n in N:
                    if any(a<e<b for e in R[n]) and any((e<a or e>b) and e not in R[x] for e in R[n]): C['BAD arch']+=1
        s,t=windows(R,N);good=[n for n in N if s[n]<t[n]]
        D={v:{v} for v in R}
        for v in sorted(G['out']):
            if v>G['m']:
                for w in G['out'][v]: D[v]|=D[w]
        for n in N:
            if s[n]>=t[n]:
                C['blind']+=1
                cand=[w for w in D[n] if w in set(good)]+[w for w in D[n] if w<=G['m']]
                sets_=[];
                for w in cand:
                    if not any(R[w]<=S for S in sets_): sets_=[S for S in sets_ if not S<=R[w]]+[R[w]]
                for k in range(1,8):
                    if any(set().union(*c)==R[n] for c in itertools.combinations(sets_,k)): C['cover',k]+=1;break
                else: C['nocover']+=1
            else: C['good']+=1
        for n in good:
            for x in good:
                for e2 in R[n]:
                    if e2<=s[n] or e2 in R[x]: continue
                    P=[p for p in R[x] if p>s[x]]
                    if any(s[n]<p<e2 for p in P) and any(p>e2 or p<=s[n] for p in P): C['BAD CRr']+=1
    print(dict(C))
