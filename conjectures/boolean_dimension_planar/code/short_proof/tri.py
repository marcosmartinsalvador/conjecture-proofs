"""Random maps from triangulations: ports on a line, random nodes above, random order; optional node d on top that reaches the two outer ports.
Output as in onesource.build: E, rot, order, m (digraph x0 -> ports -> nodes)."""
import random,math,collections
def orient(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def greedy(P,ids,m,rng):
    w=rng.choice([0,.5,3]);L=sorted((math.dist(P[a],P[b])*(1+w*rng.random()),a,b) for i,a in enumerate(ids) for b in ids[i+1:] if max(a,b)>m);R=[]
    for _,a,b in L:
        A,B=P[a],P[b]
        if all(a in(c,d) or b in(c,d) or not(orient(A,B,P[c])*orient(A,B,P[d])<0 and orient(P[c],P[d],A)*orient(P[c],P[d],B)<0) for c,d in R): R.append((min(a,b),max(a,b)))
    return R
def tri(rng,n,m,top=True,keep=1.0,kp=1.0,bias=0.0):
    P={p:(p*10/(m+1)+rng.uniform(-.2,.2)*10/(m+1),0.) for p in range(1,m+1)};P[0]=(5.,-1000.)
    for v in range(m+1,m+1+n): P[v]=(rng.uniform(.3,9.7),rng.uniform(.2,6) if rng.random()<.6 else rng.uniform(.1,1.5))
    if top:
        P[1]=(-30.,0.);P[m]=(40.,0.);P[m+1]=(5.,60.)
    ids=[v for v in P if v];ed=set(greedy(P,ids,m,rng))
    ed={(a,b) for a,b in ed if b>m and (rng.random()<(keep*kp if a<=m else keep) or (b==m+1 and a in(1,m)))}
    if top: ed|={(1,m+1),(m,m+1)};ed={(a,b) for a,b in ed if not (b==m+1 and a<=m and a not in(1,m)) and not (a in(1,m) and b!=m+1)}
    no=list(range(m+1,m+1+n));no.sort(key=lambda v:-bias*P[v][1]+rng.random())
    if top: no.remove(m+1);no=[m+1]+no
    while 1:
        pos={0:0};pos.update({p:p for p in range(1,m+1)});pos.update({v:m+1+i for i,v in enumerate(no)})
        E={}
        for a,b in ed:
            if a in pos and b in pos:
                if pos[a]>pos[b]: a,b=b,a
                E[(a,b)]=(a,b)
        ind=collections.Counter(b for a,b in E.values());bad=[v for v in no if not ind[v]]
        if not bad: break
        no=[v for v in no if ind[v]]
    for p in range(1,m+1): E[('S',p)]=(0,p)
    rot=collections.defaultdict(list)
    for e,(a,b) in E.items():
        for v,w in((a,b),(b,a)): rot[v].append((math.atan2(P[w][1]-P[v][1],P[w][0]-P[v][0]),e))
    rot={v:[e for _,e in sorted(r,key=lambda z:-z[0])] for v,r in rot.items()}
    return E,rot,[0]+list(range(1,m+1))+no,m
