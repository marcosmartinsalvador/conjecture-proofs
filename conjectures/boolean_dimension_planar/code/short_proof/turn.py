"""right-turning paths with the corner next to the left-most path; windows for these sets.
usage: turn.py seconds seed"""
import sys,random,time,collections
sys.path.insert(0,'..')
from v3 import from_inst,mirror,normal,reach,isE
from arch import gen,INF
def bits(x): return [i for i in range(x.bit_length()) if x>>i&1]
def outs(P):
    o=collections.defaultdict(list);i=collections.defaultdict(list)
    for e,(a,b) in P.E.items():
        if isE(e): o[a].append(e);i[b].append(e)
    return o,i
def leftmost(P):
    """parent out-edge of each node in the left-first search from the line upwards"""
    par={};sys.setrecursionlimit(10000)
    def go(v,e):
        c=P.rot[v];k=c.index(e);o=c[k:]+c[:k];o=[o[0]]+o[:0:-1]   # clockwise from e
        for x in o[1:]:
            if isE(x) and P.E[x][1]==v and P.E[x][0] not in par: par[P.E[x][0]]=x;go(P.E[x][0],x)
    for p in range(1,P.m+1):
        for x in P.rot.get(p,[]):
            if isE(x) and P.E[x][1]==p and P.E[x][0] not in par: par[P.E[x][0]]=x;go(P.E[x][0],x)
    return par
def turn(P):
    """R[(v,i)]: ports reached by right-turning paths that leave v by u_i or later; R[v]=R[(v,1)]"""
    par=leftmost(P);R={p:1<<p for p in range(1,P.m+1)};ent={};S={p:1<<p for p in range(1,P.m+1)}
    for v in P.order:
        if v<=P.m: continue
        c=[e for e in P.rot[v] if isE(e)];w=c.index(par[v]);c=c[w:]+c[:w]   # ccw from W-edge
        isout=[P.E[e][0]==v for e in c];last=max(i for i,b in enumerate(isout) if b)
        order=c[last+1:]+c[:last+1];us=[e for e in order if P.E[e][0]==v];k=len(us)
        T=[0]*(k+2)
        for i in range(k,0,-1):
            e=us[i-1];h=P.E[e][1];T[i]=T[i+1]|(1<<h if h<=P.m else S[(h,ent[e])]);S[(v,i)]=T[i]
        j=1
        for e in order:
            if P.E[e][0]==v: j+=1
            else: ent[e]=j
        R[v]=T[1]
    return R,S
def rev(x,m): return sum(1<<(m+1-i) for i in range(1,m+1) if x>>i&1)
def windows(S):
    """s,t for every set of the family"""
    fam=sorted(set(S));B={x:bits(x) for x in fam};res={}
    for n in fam:
        s,t=-INF,INF
        for x in fam:
            d=n&~x
            if d:
                b=B[x]
                for e in bits(d):
                    if b[0]<e<b[-1]: s=max(s,max(p for p in b if p<e));t=min(t,min(p for p in b if p>e))
        res[n]=(s,t)
    return res
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();sh=0
    while time.time()-t0<T:
        G=gen(rng);P=from_inst(G);m=P.m;Q=mirror(P);C['maps']+=1
        F,_=reach(P)
        for nm,X in (('r',P),('l',Q)):
            N=normal(X);RN,_=reach(N);W=windows([RN[v] for v in N.order])
            b=sum(1 for s,t in W.values() if s>=t);C['normal form, sets',nm]+=len(W);C['normal form, NO window',nm]+=b
        A,SA=turn(P);B,SB=turn(Q)
        for nm,X in (('r',SA),('l',SB)):
            W=windows(list(X.values()));b=sum(1 for s,t in W.values() if s>=t);C['turn sets',nm]+=len(W);C['turn NO window',nm]+=b
        g=lambda v: m+1-v if v<=m else v
        D={v:{v} for v in F}
        for v in P.order:
            for e,(a,h) in P.E.items():
                if isE(e) and a==v: D[v]|=D[h]
        for v in P.order:
            if v<=m: continue
            if any(z!=v and F[z]==F[v] for z in D[v]): C['not maximal']+=1;continue
            u=A[v]|rev(B[v],m)
            C['cover ok' if u==F[v] else 'cover BAD']+=1
            if A[v]&~F[v]: C['?']+=1
            if u!=F[v] and sh<2 and len(G['out'])<14: sh+=1;print('EX',G['out'],'v',v,bits(F[v]),bits(A[v]),bits(rev(B[v],m)))
    print(dict(sorted(C.items(),key=str)))
