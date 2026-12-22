"""An earlier version of the weights. Used here for its function wood, which finds the three orders (a Schnyder wood)."""
import sys, math, random
from collections import defaultdict, deque
from fractions import Fraction as Q
from families import fam
from hierarchy_test import orient, areas, Tri
import flint

def wood(T):
    """Schnyder wood by removing chordless border corners; out[v][i], i=0,1,2, towards corner i"""
    n=T.n; nb={}
    for v in range(n):
        d={a:b for (x,a),(f,b) in T.nx.items() if x==v}   # a -> next neighbour ccw
        nb[v]=d
    adj={v:set(nb[v])|set(nb[v].values()) for v in range(n)}
    adj[0]|={1,2}; adj[1]|={0,2}; adj[2]|={0,1}
    alive=set(range(n)); out={v:[None]*3 for v in range(n)}
    border=[0,2,1]                      # from a1 to a2 over a3
    while len(border)>2:
        pos={v:i for i,v in enumerate(border)}
        for i in range(1,len(border)-1):
            v=border[i]
            if all(abs(pos[w]-i)==1 for w in adj[v] if w in pos and w in alive): break
        else: raise Exception('no chordless corner')
        l,r=border[i-1],border[i+1]
        if v>2: out[v][0]=l; out[v][1]=r
        # neighbours of v from l to r in rotational order among alive
        inner=[w for w in adj[v] if w in alive and w not in(l,r)]
        # order them: walk faces from l
        seq=[]; w=l
        while w!=r:
            c=[x for x in adj[v]&adj[w] if x in alive and x not in seq and x!=l and (((v,w) in T.nx and T.nx[v,w][1]==x) or ((w,v) in T.nx and T.nx[w,v][1]==x))]
            assert len(c)==1,(v,w,c); w=c[0]
            if w!=r: seq.append(w)
        assert set(seq)==set(inner)
        for w in seq: out[w][2]=v
        alive.discard(v); border[i:i+1]=seq
    for v in range(3,n): assert None not in out[v] and len(set(out[v]))==3
    return out

class Reg:
    def __init__(s,T,faces,side,parent=None,cut=None,depth=0):
        """side: dict directed border edge (x,y) (region on the left) -> label"""
        s.T=T; s.faces=faces; s.side=side; s.parent=parent; s.cut=cut; s.depth=depth
        s.nxt={x:y for x,y in side}; assert len(s.nxt)==len(side)
        s.at=defaultdict(set)
        for (x,y),l in side.items(): s.at[x].add(l); s.at[y].add(l)
        st=next(iter(s.nxt)); c=[st]
        while s.nxt[c[-1]]!=st: c.append(s.nxt[c[-1]])
        assert len(c)==len(side); s.cyc=c
        assert len(set(side.values()))>=3
        s.inner={v for f in faces for v in T.F[f]}-set(c)

def pieces(R,cutE):
    T=R.T; left=set(R.faces); out=[]
    while left:
        f0=left.pop(); comp={f0}; st=[f0]; sd={}
        while st:
            f=st.pop(); a,b,c=T.F[f]
            for x,y in((a,b),(b,c),(c,a)):
                e=frozenset((x,y))
                if e in cutE: sd[x,y]=cutE[e]
                elif (x,y) in R.side: sd[x,y]=R.side[x,y]
                else:
                    g=T.nx[y,x][0]
                    if g in left: left.discard(g); comp.add(g); st.append(g)
        out.append((comp,sd))
    return out

def legs(R,out,v):
    L=[]
    for i in range(3):
        P=[v]
        while len(P)==1 or P[-1] in R.inner: P.append(out[P[-1]][i])
        assert P[-1] in R.nxt; L.append(P)
    assert len(set(sum([P[1:] for P in L],[])))==sum(len(P)-1 for P in L)      # legs disjoint
    x=[P[-1] for P in L]; assert not (R.at[x[0]]&R.at[x[1]]&R.at[x[2]])        # ends not all on one side
    return L

class Hier:
    def __init__(s,T):
        s.T=T; s.out=wood(T); s.cnt=3; s.cuts=[]; s.leaf={}; s.D=0
        root=Reg(T,set(range(len(T.F))),{(0,1):0,(1,2):1,(2,0):2}); s.root=root
        s.solve(root,None,set())
    def docut(s,R,L):
        lab={}; E={}
        for P in L:
            for e in zip(P,P[1:]): E[frozenset(e)]=s.cnt
            s.cnt+=1
        d=R.depth+1; cut=(d,L); s.cuts.append(cut); s.D=max(s.D,d)
        return [Reg(s.T,c,sd,R,cut,d) for c,sd in pieces(R,E)]
    def solve(s,R,thr,used):
        """thr: current threshold (pieces with more faces are big); used: colours already used"""
        st=[(R,None,frozenset())]
        while st:
            R,thr,used=st.pop(); m=len(R.faces)
            if m==1: s.leaf[next(iter(R.faces))]=R; continue
            if thr is None or m<=thr: thr=(2*m+1)//3; used=frozenset()
            if not R.inner:
                best=None
                for f in R.faces:
                    a,b,c=s.T.F[f]
                    for x,y in((a,b),(b,c),(c,a)):
                        if (x,y) in R.side: continue
                        assert not R.at[x]&R.at[y]                              # chord is legal
                        k=max(len(c) for c,_ in pieces(R,{frozenset((x,y)):-1}))
                        if best is None or k<best[0]: best=(k,[[x,y]])
                assert best[0]<=(2*m+1)//3
                for S in s.docut(R,best[1]): st.append((S,None,frozenset()))
                continue
            big=None; ok=None
            for v in R.inner:
                L=legs(R,s.out,v)
                E={}
                for i,P in enumerate(L):
                    for e in zip(P,P[1:]): E[frozenset(e)]=i
                f=[None]*3
                for c,sd in pieces(R,E):
                    i=3-sum({l for (a,b),l in E_l(sd,E)})
                    assert f[i] is None; f[i]=len(c)
                assert None not in f
                bi=[i for i in range(3) if f[i]>thr]
                if not bi: 
                    if ok is None or max(f)<ok[0]: ok=(max(f),v,L)
                for i in bi:
                    assert i not in used, 'colour big again'
                    if big is None or f[i]<big[0]: big=(f[i],i,v,L)
            if ok:
                for S in s.docut(R,ok[2]): st.append((S,None,frozenset()))
            else:
                k,i,v,L=big
                for S in s.docut(R,L):
                    st.append((S,thr,used|{i}) if len(S.faces)>thr else (S,None,frozenset()))

def E_l(sd,E): return [((x,y),E[frozenset((x,y))]) for x,y in sd if frozenset((x,y)) in E]

def weights(H,eps,kap):
    J={}                      # first round in which a cut ends at x, after the birth of x
    ends=defaultdict(list)
    for d,L in H.cuts:
        for P in L: ends[P[-1]].append(d)
        if len(L)==1: ends[L[0][0]].append(d)
    cond={}; Lam=[]; lens={}
    for d,L in H.cuts:
        for P in L:
            mu=[flint.fmpq(1)]+[kap**(min(e for e in ends[x] if e>d)-d) for x in P[1:-1]]+[flint.fmpq(1)]
            l=[a+b for a,b in zip(mu,mu[1:])]; Lam.append(sum(l,flint.fmpq(0))); lens[tuple(P)]=l
            for e,x in zip(zip(P,P[1:]),l): cond[frozenset(e)]=eps**d/x
    return cond,Lam,lens

def climb(H,f,lens):
    """lower bound for the area of f from the paths, eps -> 0"""
    R=H.leaf[f]; X=list(H.T.F[f]); b=1.0
    def good(R,t): return len(set(t))==3 and not (R.at[t[0]]&R.at[t[1]]&R.at[t[2]])
    while R.parent is not None:
        P0=R.parent; d,L=R.cut; assert good(R,X)
        old=set(P0.nxt); new=[x for x in X if x not in old]; keep=[x for x in X if x in old]
        S=lambda P,i,j: float(sum(lens[tuple(P)][i:j],flint.fmpq(0)))
        opts=[]
        if len(L)==1:
            P=L[0]; k=len(P)-1; tot=S(P,0,k)
            if not new: opts.append((1.0,keep))
            elif len(new)==1:
                i=P.index(new[0]); opts+=[(S(P,i,k)/tot,keep+[P[0]]),(S(P,0,i)/tot,keep+[P[k]])]
            else:
                i,j=sorted(P.index(x) for x in new); assert len(new)==2
                opts.append((S(P,i,j)/tot,keep+[P[0],P[k]]))
        else:
            # leaves of the tripod used; gap = product over the two legs cut, divided by the sum over pairs
            Ls=[S(P,0,len(P)-1) for P in L]; Z=Ls[0]*Ls[1]+Ls[1]*Ls[2]+Ls[0]*Ls[2]
            v=L[0][0]
            loc=[]
            for x in new:
                if x==v: loc.append((None,0))
                else:
                    a=[i for i in range(3) if x in L[i]][0]; loc.append((a,L[a].index(x)))
            import itertools
            for tgt in itertools.permutations(range(3),len(new)):
                # path of each new corner to the end of leg tgt; must be disjoint
                usedv=[]; seg=[[] for _ in range(3)]
                for (a,i),t in zip(loc,tgt):
                    if a==t: vs=L[t][i:]; seg[t].append((i,len(L[t])-1))
                    else:
                        vs=(L[a][i::-1] if a is not None else [v])+L[t][1:]
                        if a is not None: seg[a].append((0,i))
                        seg[t].append((0,len(L[t])-1))
                    usedv+=vs
                if len(set(usedv))<len(usedv): continue
                # free part of each leg
                fr=[]
                for a in range(3):
                    cov=[False]*(len(L[a])-1)
                    for i,j in seg[a]:
                        for z in range(i,j): cov[z]=True
                    fr.append(sum(float(l) for l,c in zip(lens[tuple(L[a])],cov) if not c))
                cnt=sum(1 for x in fr if x==0)
                # sum of l_e l_e' over free pairs in different legs (forests containing the used part)
                # the used part joined to the root: number of omitted edges is always 2
                w=0.0
                E=[(a,z,float(lens[tuple(L[a])][z])) for a in range(3) for z in range(len(L[a])-1)]
                # omitted pairs must avoid the used edges and leave a rooted forest: different legs, or v rooted by used part
                cov=set((a,z) for a in range(3) for i,j in seg[a] for z in range(i,j))
                free=[e for e in E if (e[0],e[1]) not in cov]
                for x in range(len(free)):
                    for y in range(x+1,len(free)):
                        if free[x][0]!=free[y][0]: w+=free[x][2]*free[y][2]
                opts.append((w/Z,keep+[L[t][-1] for t in tgt]))
        opts=[o for o in opts if good(P0,o[1])]
        assert opts, 'climb fails'
        g,X=max(opts,key=lambda o:o[0]); assert g>0
        b*=g; R=P0
    assert set(X)=={0,1,2}
    return b

if __name__=='__main__':
    names=sys.argv[1].split(','); sizes=[int(x) for x in sys.argv[2].split(',')]; seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
    for name in names:
        for n in sizes:
            F=[f for f in fam(name,n,seed) if set(f)!={0,1,2}]
            n=max(max(f) for f in F)+1; F=orient(F); assert len(F)==2*n-5
            T=Tri(n,F); H=Hier(T); lg=math.log(n); res=[]
            for eps,kap in((flint.fmpq(1,4),flint.fmpq(1,4)),(flint.fmpq(1,16),flint.fmpq(1,4)),(flint.fmpq(1,10**6),flint.fmpq(1,4))):
                cond,Lam,lens=weights(H,eps,kap); assert len(cond)==3*n-9
                a=areas(T,cond,prec=1500); assert all(x>0 for x in a)
                bd=[climb(H,f,lens) for f in range(len(F))]
                ratio=min(float((x/flint.arb(y)).mid()) for x,y in zip(a,bd))
                m=min(float(x.log().mid()) for x in a); vals=[float(flint.arb(c).log().mid()) for c in cond.values()]
                res.append(f"area {-m/lg:5.2f} bound {-math.log(min(bd))/lg:5.2f} min area/bound {ratio:8.2e} weights {(max(vals)-min(vals))/lg:5.2f} maxlen {float(max(Lam)):4.2f}")
            print(f"{name:7s} n={n:4d} rounds={H.D:3d} ({H.D/math.log2(n):4.2f} log2 n) | "+" | ".join(res),flush=True)
