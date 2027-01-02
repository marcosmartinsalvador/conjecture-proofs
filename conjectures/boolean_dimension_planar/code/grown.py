# The part W_3 of (B3) in PROOF.md, part B, is rare in random families. This grows families that contain many edges u -> w inside W_3:
# for every edge, S runs over the components of G without u, w and their neighbours (the largest possible sets S).
# Usage: python3 grown.py SECONDS SEED SIZE
from own54 import *
def norm(t):
    pts=sorted((t[i][k],i,k) for i in range(len(t)) for k in range(3));r=[[0]*3 for _ in t]
    for p,(x,i,k) in enumerate(pts): r[i][k]=p
    return sorted([tuple(x) for x in r],key=lambda z:z[1])
def ok(t,v):
    l,e,f=v
    for L,E,F in t:
        if l<L<e<E or L<l<E<e or e<E<f<F or E<e<F<f: return False
    return True
def mutate(t,rng):
    t=list(t)
    for _ in range(rng.randint(1,4)):
        z=rng.random()
        if z<.35:
            l,e,f=rng.choice(t);a,b,c=(rng.uniform(.01,.4) for _ in range(3))
            v=(l-a,e+b,f-c) if rng.random()<.5 else (l+a,e-b,f+c)
        elif z<.8:
            M=3*len(t);e=rng.uniform(-1,M);w=rng.choice([2,5,12,M]);v=(e-rng.uniform(0,w),e,e+rng.uniform(0,w))
        else:
            if len(t)>6: t.pop(rng.randrange(len(t)))
            continue
        if ok(t,v): t=norm(t+[v])
    return norm(t)
def comps(a,V):
    V=set(V);out=[]
    while V:
        v=V.pop();C={v};st=[v]
        while st:
            x=st.pop()
            for u in a[x]&V: V.discard(u);C.add(u);st.append(u)
        out.append(C)
    return out
SEED=[(0,1,5),(14,15,61),(13,16,40),(12,17,39),(11,18,38),(10,19,37),(9,20,36),(8,21,35),(7,22,34),(6,23,33),(4,24,25),(41,42,60),(32,43,58),(31,44,57),(30,45,56),(29,46,55),(28,47,54),(27,48,53),(26,49,52),(3,50,51),(59,62,66),(2,63,65),(64,67,68)]  # a small family with edges inside W_3
def score(t,rng,st):
    n=len(t);I,O=dirs(t);a=[set(I[i])|set(O[i]) for i in range(n)];kinds=set();turn=False;done={}
    for u in range(n):
        for w in O[u]:
            V=set(range(n))-a[u]-a[w]-{u,w}
            for C in comps(a,V):
                if len(C)<4: continue
                S=tuple(sorted(C))
                inJ=lambda v:any(t[v][0]<x<t[v][1] for s in S for x in t[s]);inA=lambda v:any(t[v][1]<x<t[v][2] for s in S for x in t[s])
                if not(inJ(u) and inA(u) and inJ(w) and inA(w)): continue
                if S not in done: done[S]=tree(t,S,O)
                cuts,up,lo,dep=done[S];s,m=slotter(cuts);x,y,z=s(t[u][1]),s(t[u][2]),s(t[w][1])
                assert len({x,y,z})==3 and lo[x]==lo[y] and up[y]==up[z],('BAD',t)
                assert dep[x]%3!=dep[z]%3,('BAD',t);st['edges']+=1;kinds.add((S,x,y,z));turn|=abs(dep[z]-dep[x])==1;st['diff',dep[z]-dep[x]]+=1;st['maxS']=max(st['maxS'],len(S))
    return len(kinds)*(3 if turn else 1)
T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));n0=int(sys.argv[3]);st=collections.Counter();t0=time.time();pop=[];mx=0;best=0
while time.time()-t0<T:
    if len(pop)<4: t=norm(SEED)
    elif rng.random()<.01: t=norm(rand(rng.randint(60,110),rng,rng.choice([.3,.6,1,1.5]),rng.choice([.3,.6,1,1.5,3])))
    else: t=mutate(rng.choice(pop)[1],rng)
    sc=score(t,rng,st)
    if sc==0: continue
    if len(t)>n0:
        for _ in range(60):
            if len(t)<=n0: break
            i=rng.randrange(len(t));q=norm(t[:i]+t[i+1:])
            if score(q,rng,st)>=max(1,sc*.7): t=q
        sc=score(t,rng,st)
    pop.append((sc,t));pop.sort(key=lambda z:-min(z[0],30)/len(z[1])**.5-3*rng.random());pop=pop[:25]
    if rng.random()<.3: c,d=colour(t,rng,st);mx=max(mx,c);st['full']+=1
print(n0,pop[0][0] if pop else None,len(pop[0][1]) if pop else None,{k:v for k,v in st.items()},'colours',mx);print(min(pop,key=lambda z:len(z[1]))[1] if pop else '')
