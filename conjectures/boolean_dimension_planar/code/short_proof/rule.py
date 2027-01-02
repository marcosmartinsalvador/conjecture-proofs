"""The one-source rule in its final form (PROOF.md, A4): every comparison is one of finitely many weak orders; the answer is compared with the truth.
usage: rule.py seconds seed"""
import sys,random,time,collections
import onesource as O
from gam import info
INF=10**9
def test(E,rot,order,C,ex):
    p1,e1,q1,p2,e2,q2,R,rev=info(E,rot,order);N=len(order)
    l={v:min(p1[z] for z in R[v]) for v in order};l2={v:min(p2[z] for z in R[v]) for v in order}
    topo={v:i for i,v in enumerate(order)}
    A=lambda a,b: p1[a]<=p1[b]<e1[a]
    A2=lambda a,b: p2[a]<=p2[b]<e2[a]
    J=lambda u,b: p1[b]<p1[u] and not A(b,u) and p2[b]<p2[u] and not A2(b,u)
    B={};B2={}
    for w in order:
        s=len(rev[w])-1
        if s<0: continue
        D=[u for u in order if rev[u]==rev[w][:s] and J(u,w) and w not in R[u] and l[u]<=p1[w] and l2[u]<=p2[w]]
        B[w]=min([2*l[u] for u in D],default=INF);B2[w]=min([2*l2[u] for u in D],default=INF)
    up=lambda v,j: (rev[v]+[v])[j]
    key={}
    for t in (0,1):
        for v in order:
            s=len(rev[v]);ix=[i for i in range(s) if i%2==t];f=s%2==t
            key[t,0,v]=[B[up(v,i+1)] for i in ix]+([2*l[v]+1] if f else [])
            key[t,1,v]=[B2[up(v,i+1)] for i in ix]+([2*l2[v]+1] if f else [])
            key[t,2,v]=[2*p1[up(v,i+1)]+1 for i in ix]+([2*l[v]] if f else [])
            key[t,3,v]=[2*p2[up(v,i+1)]+1 for i in ix]+([2*l2[v]] if f else [])
    for b in order:
        for u in order:
            if u==b: continue
            t=b in R[u]
            if A(u,b) or A2(u,b): r=True
            elif not J(u,b) or not ((l[u],topo[u])<(l[b],topo[b]) and (l2[u],topo[u])<(l2[b],topo[b])): r=False
            elif len(rev[u])==len(rev[b]): r=True
            else:
                h=len(rev[u])%2;k=[key[h,i,u]<key[h,i,b] for i in range(4)]
                r=k[2] and k[3] and (k[0] or k[1]);C['last case',t,tuple(k)]+=1
            C['right' if r==t else 'WRONG']+=1
            if r!=t and N<ex[0]: ex[0]=N;ex[1]=(u,b,t,dict(E),rot)
def hand():
    """the map in which two dangerous places surround a true one from both sides: 0 c, d ..., given by straight coordinates"""
    P={'c':(0,10),'L':(-9,3),'M':(9,3),'d':(0,-8),'v1':(4,-2),'p':(1.2,-5),'q':(-1.2,-5),'w':(0,-1),'b':(0,-4),'t1':(3,1),'t2':(-3,1),'v2':(-4,-2),'x':(0,6),'u1':(6,4),'u2':(-6,4)}
    G=['cL','cM','Ld','Md','cx','cu1','cu2','dv1','dp','dq','dv2','pw','qw','wb','wt1','wt2','xw','u1v1','u1t1','u2v2','u2t2']
    import math
    E={}
    for i,s in enumerate(G):
        a=next(k for k in P if s.startswith(k) and s[len(k):] in P);E[('E',i)]=(a,s[len(a):])
    rot={}
    for v in P:
        d=[(math.atan2(P[y][1]-P[v][1],P[y][0]-P[v][0]),e) for e,(a,h) in E.items() for y in ((h,) if a==v else (a,) if h==v else ())]
        rot[v]=[e for _,e in sorted(d,reverse=True)]
    rot['c']=[e for e in rot['c']];i=[E[e][1] for e in rot['c']].index('M');rot['c']=rot['c'][i:]+rot['c'][:i]
    o=lambda a,b,c:(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    for a,b in E.values():
        for g,h in E.values():
            if len({a,b,g,h})==4: assert not(o(P[a],P[b],P[g])*o(P[a],P[b],P[h])<0 and o(P[g],P[h],P[a])*o(P[g],P[h],P[b])<0),(a,b,g,h)
    order=['c','x','u1','u2','L','M','d','v1','v2','p','q','w','t1','t2','b']
    ren={v:i for i,v in enumerate(order)}
    return {e:(ren[a],ren[b]) for e,(a,b) in E.items()},{ren[v]:r for v,r in rot.items()},list(range(len(order))),ren
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[99,None]
    E,rot,order,ren=hand();test(E,rot,order,C,ex);print('by hand',dict(C),ex[1] and ex[1][:3],ren if ex[1] else '')
    while time.time()-t0<T:
        G=O.gen(rng);E,rot,order,m=O.build(G);C['maps']+=1;test(E,rot,order,C,ex)
    for k,v in sorted(C.items(),key=str): print(k,v)
    print(ex)
