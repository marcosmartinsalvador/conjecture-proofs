"""Check sections 1 and 2 of PROOF.md on real trees: spine rules, (1a), (1b), (2a), (2b), (2c). Both deletion rules."""
import random, bisect
def ins(t,k):
    if t is None: return [None,k,None]
    if k<t[1]: t[0]=ins(t[0],k)
    else: t[2]=ins(t[2],k)
    return t
def popmin(t):
    if t[0] is None: return t[1],t[2]
    m,t[0]=popmin(t[0]); return m,t
def dele(t,k,textbook):
    if k<t[1]: t[0]=dele(t[0],k,textbook); return t
    if k>t[1]: t[2]=dele(t[2],k,textbook); return t
    if t[2] is None: return t[0]
    if textbook and t[0] is None: return t[2]
    t[1],t[2]=popmin(t[2]); return t
def spine(t):
    r=[]
    while t: r.append(t[1]); t=t[0]
    return set(r)
def ipl(t,d=0): return 0 if t is None else d+ipl(t[0],d+1)+ipl(t[2],d+1)
def run(n,T,rng,textbook):
    keys=[rng.random() for _ in range(n)]; t=None
    for k in keys: t=ins(t,k)
    sp0=spine(t); W=[(min(keys),0)]           # walkers from every m_t: list of positions
    walk={0:min(keys)}; old=set(sp0); pairs=[]  # pairs: [X,Y]
    for s in range(1,T+1):
        i=rng.randrange(n); x=keys[i]; S=spine(t); srt=sorted(keys); j=srt.index(x); nxt=srt[j+1] if j+1<n else None
        t=dele(t,x,textbook); hop=lambda p: nxt if p==x else p
        exp=S if x not in S else (S-{x})|({nxt}-{None})
        S1=spine(t); assert (S1>=exp if textbook else S1==exp)
        walk={a:hop(p) for a,p in walk.items() if p is not None}; walk={a:p for a,p in walk.items() if p is not None}
        old={hop(p) for p in old}-{None}; pairs=[[hop(a) if a is not None else None, hop(b) if b is not None else None] for a,b in pairs]
        y=rng.random(); newmin=n>1 and y<min(k for q,k in enumerate(keys) if q!=i)
        Y=min(k for q,k in enumerate(keys) if q!=i)
        keys[i]=y; t=ins(t,y); S2=spine(t); assert S2==S1|({y} if newmin else set())
        walk[s]=min(keys)
        if newmin: pairs.append([y,Y])
        Q=set(walk.values()); assert Q<=S2
        if not textbook: assert S2<=Q|old
        assert len(Q)<=1+sum(1 for a,b in pairs if b is not None and a!=b)
        if s%7==0:
            srt=sorted(keys); I=ipl(t); assert I>=sum(1 for a in srt for z in S2 if a<z)
            ss=sorted(S2); cnt=sum(1 for a in srt for b in srt if bisect.bisect_left(ss,max(a,b))-bisect.bisect_right(ss,min(a,b))<=0)
            assert I<=n*len(S2)+cnt
rng=random.Random(5)
for textbook in (False,True):
    for rep in range(150): run(rng.randint(2,25),300,rng,textbook)
print("ok: 300 runs of 300 updates")
