"""An earlier attempt at the weights, by long paths. Used here for its functions orient, areas and Tri: orientation of the faces,
and the exact face areas of a weighted Tutte drawing (python-flint)."""
import sys, random, math, heapq
from collections import defaultdict
from families import fam
import flint
sys.setrecursionlimit(10000)

def orient(F):
    """orient all faces coherently, outer face (0,1,2) removed; F list of vertex triples of the interior faces"""
    F=[tuple(f) for f in F]; ed=defaultdict(list)
    for i,f in enumerate(F):
        for k in range(3): ed[frozenset((f[k],f[(k+1)%3]))].append(i)
    out={}; start=ed[frozenset((0,1))][0]
    f=F[start]; k=[x for x in f if x not in(0,1)][0]
    out[start]=(0,1,k); st=[start]
    while st:
        i=st.pop(); a,b,c=out[i]
        for x,y in((a,b),(b,c),(c,a)):
            for j in ed[frozenset((x,y))]:
                if j not in out:
                    z=[w for w in F[j] if w not in(x,y)][0]; out[j]=(y,x,z); st.append(j)
    return [out[i] for i in range(len(F))]

class Tri:
    def __init__(s,n,F):
        s.n=n; s.F=F; s.nx={}
        for i,(a,b,c) in enumerate(F):
            s.nx[a,b]=(i,c); s.nx[b,c]=(i,a); s.nx[c,a]=(i,b)
        s.cond={}

class Region:
    """faces: set; cyc: ccw boundary vertices; sid[i]: side label of edge cyc[i]->cyc[i+1]"""
    def __init__(s,T,faces,cyc,sid):
        s.T=T; s.faces=faces; s.cyc=cyc; s.sid=sid
        k=len(cyc); s.sides={cyc[i]:{sid[i],sid[i-1]} for i in range(k)}
        s.adj=defaultdict(set)
        for f in faces:
            a,b,c=T.F[f]
            for x,y in((a,b),(b,c),(c,a)): s.adj[x].add(y); s.adj[y].add(x)

def ipath(R,p,q,rng,avoid=()):
    """random induced path p..q with interior vertices interior to R"""
    B=R.sides
    w=lambda: rng.random()**rng.choice((1,3))+1e-3
    D={p:0}; par={}; h=[(0,p)]; done=set()
    while h:
        d,u=heapq.heappop(h)
        if u in done: continue
        done.add(u)
        if u==q: break
        if u!=p and u in B: continue
        for v in R.adj[u]:
            if v in avoid or (v in B and v!=q): continue
            if u==p and v==q and False: continue
            nd=d+w()
            if nd<D.get(v,1e9): D[v]=nd; par[v]=u; heapq.heappush(h,(nd,v))
    if q not in done: return None
    P=[q]
    while P[-1]!=p: P.append(par[P[-1]])
    P=P[::-1]
    # shortcut to an induced path
    out=[P[0]]; i=0
    while P[i]!=q:
        j=max(j for j in range(i+1,len(P)) if P[j] in R.adj[P[i]])
        out.append(P[j]); i=j
    return out

def split(R,edges):
    """components of faces after cutting along the edge set"""
    T=R.T; left=set(R.faces); comps=[]
    while left:
        s=left.pop(); comp={s}; st=[s]
        while st:
            f=st.pop(); a,b,c=T.F[f]
            for x,y in((a,b),(b,c),(c,a)):
                if frozenset((x,y)) in edges: continue
                g=T.nx.get((y,x))
                if g and g[0] in left: left.discard(g[0]); comp.add(g[0]); st.append(g[0])
        comps.append(comp)
    return comps

def pathedges(P): return {frozenset(e) for e in zip(P,P[1:])}

def make(R,comp,lab):
    """region of a component; lab: dict edge->side label for new edges"""
    T=R.T; nxt={}
    for f in comp:
        a,b,c=T.F[f]
        for x,y in((a,b),(b,c),(c,a)):
            g=T.nx.get((y,x))
            if not g or g[0] not in comp: 
                assert x not in nxt; nxt[x]=y
    s=next(iter(nxt)); cyc=[s]
    while nxt[cyc[-1]]!=s: cyc.append(nxt[cyc[-1]])
    assert len(cyc)==len(nxt)
    old={frozenset((R.cyc[i],R.cyc[(i+1)%len(R.cyc)])):R.sid[i] for i in range(len(R.cyc))}
    sid=[lab.get(frozenset((cyc[i],cyc[(i+1)%len(cyc)])),old.get(frozenset((cyc[i],cyc[(i+1)%len(cyc)])))) for i in range(len(cyc))]
    assert None not in sid
    # check: at least three sides, each induced
    assert len(set(sid))>=3
    N=Region(T,comp,cyc,sid)
    sidev=defaultdict(set); sidee=defaultdict(int)
    for i in range(len(cyc)): sidev[sid[i]]|={cyc[i],cyc[(i+1)%len(cyc)]}; sidee[sid[i]]+=1
    for l,V in sidev.items():
        assert len(V)==sidee[l]+1
        assert sum(len(N.adj[v]&V) for v in V)==2*sidee[l], 'side not induced'
    return N

def right(R,Q,legs=()):
    """faces to the right of the path Q (oriented), cut also along the other legs"""
    T=R.T; E=pathedges(Q)
    for P in legs: E|=pathedges(P)
    st=[]; comp=set()
    for a,b in zip(Q,Q[1:]):
        g=T.nx.get((b,a))
        if g and g[0] in R.faces and g[0] not in comp: comp.add(g[0]); st.append(g[0])
    while st:
        f=st.pop(); a,b,c=T.F[f]
        for x,y in((a,b),(b,c),(c,a)):
            if frozenset((x,y)) in E: continue
            g=T.nx.get((y,x))
            if g and g[0] in R.faces and g[0] not in comp: comp.add(g[0]); st.append(g[0])
    return comp

def push(R,Q,rng,forb):
    """push the induced path Q across a random face on its right whose third corner is interior; None if stuck"""
    T=R.T; opts=[]
    for a,b in zip(Q,Q[1:]):
        g=T.nx.get((b,a))
        if g and g[0] in R.faces and g[1] not in R.sides and g[1] not in forb: opts.append(g[1])
    if not opts: return None
    e=rng.choice(opts); nb=[i for i,v in enumerate(Q) if v in R.adj[e]]
    return Q[:nb[0]+1]+[e]+Q[nb[-1]:]

def sweep(R,p,q,rng,forb=(),legs=()):
    """induced paths p..q swept across the region; returns best (largest piece, path)"""
    Q=ipath(R,p,q,rng,avoid=forb)
    if Q is None: return None
    m=len(R.faces); r=len(right(R,Q,legs)); best=(max(r,m-r),Q)
    if 2*r<m: Q=Q[::-1]; r=m-r
    while 2*r>m:
        Q=push(R,Q,rng,forb)
        if Q is None: break
        r=len(right(R,Q,legs)); best=min(best,(max(r,m-r),Q),key=lambda t:t[0])
    return best

def best_cut(R,rng,tries):
    B=R.cyc; k=len(B); m=len(R.faces); best=None
    def upd(c,legs):
        nonlocal best
        if best is None or c<best[0]: best=(c,legs)
    pairs=[(p,q) for i,p in enumerate(B) for q in B[i+1:] if not R.sides[p]&R.sides[q]]
    rng.shuffle(pairs)
    ch=[(p,q) for p,q in pairs if q in R.adj[p]]
    for p,q in ch[:tries]:
        r=len(right(R,[p,q])); upd(max(r,m-r),[[p,q]])
    chs=set(ch)
    for p,q in [x for x in pairs if x not in chs][:tries]:
        b=sweep(R,p,q,rng)
        if b: upd(b[0],[b[1]])
        if best[0]<=.6*m: return best
    # tripods: centre d, two single-edge legs d-g, d-h, third leg swept
    inner=[v for v in R.adj if v not in R.sides]; rng.shuffle(inner)
    cand=[]
    for d in inner:
        nb=[g for g in B if g in R.adj[d]]
        for i,g in enumerate(nb):
            for h in nb[i+1:]: cand.append((d,g,h))
    rng.shuffle(cand)
    for d,g,h in cand[:tries if k>3 else 10**9]:
        ys=[y for y in B if y not in(g,h) and not R.sides[y]&R.sides[g]&R.sides[h]]
        if not ys: continue
        y=rng.choice(ys)
        if y in R.adj[d]: P=[d,y]
        else:
            b=sweep(R,d,y,rng,forb=(g,h),legs=([d,g],[d,h]))
            if not b: continue
            P=b[1]
        legs=[[d,g],[d,h],P]
        E=set().union(*[pathedges(x) for x in legs])
        upd(max(len(x) for x in split(R,E)),legs)
        if best[0]<=.6*m: return best
    return best

def decompose(T,tries,seed):
    rng=random.Random(seed); cnt=[3]
    root=Region(T,set(range(len(T.F))),[0,1,2],[0,1,2])
    cuts=[]; st=[(root,1)]; D=0; worst=0
    while st:
        R,d=st.pop()
        if len(R.faces)==1: D=max(D,d-1); continue
        b=None; t=tries
        while b is None: b=best_cut(R,rng,t); t*=2
        c,legs=b
        worst=max(worst,c/len(R.faces)) if len(R.faces)>8 else worst
        lab={}
        for P in legs:
            for e in pathedges(P): lab[e]=cnt[0]
            cnt[0]+=1
        cuts.append((d,legs))
        for comp in split(R,set(lab)): st.append((make(R,comp,lab),d+1))
    return cuts,D,worst

def lengths(cuts):
    dep={}
    for d,legs in cuts:
        for P in legs:
            for x in((P[0],P[-1]) if len(legs)==1 else (P[-1],)): dep[x]=min(dep.get(x,10**9),d) if False else dep.get(x,[])+[d]
    L={}
    def rec(P,i,j,tot,d,j0):
        # edges i..j-1 of P share tot; interior vertices i+1..j-1
        if j-i==1: L[frozenset((P[i],P[j]))]=(tot,d); return
        def first(v):
            c=[x for x in dep.get(v,[]) if x>d]
            return min(c) if c else 10**9
        m=min(first(P[k]) for k in range(i+1,j))
        cutp=[i]+[k for k in range(i+1,j) if first(P[k])==m]+[j]
        for a,b in zip(cutp,cutp[1:]): rec(P,a,b,tot/(len(cutp)-1),d,j0)
    for d,legs in cuts:
        for P in legs:
            k=len(P)-1
            if k<=2: 
                for e in zip(P,P[1:]): L[frozenset(e)]=(flint.fmpq(1,k),d)
            else:
                L[frozenset(P[:2])]=(flint.fmpq(1,4),d); L[frozenset(P[-2:])]=(flint.fmpq(1,4),d)
                rec(P,1,k-1,flint.fmpq(1,2),d,0)
    return L

def areas(T,cond,prec=600):
    flint.ctx.prec=prec
    n=T.n; N=n-3
    A=flint.arb_mat(N,N); b=flint.arb_mat(N,2)
    pos={0:(0,0),1:(1,0),2:(0,1)}
    diag=[flint.arb(0)]*N
    for e,c in cond.items():
        u,v=tuple(e); c=flint.arb(c)
        for x,y in((u,v),(v,u)):
            if x>=3:
                diag[x-3]=diag[x-3]+c
                if y>=3: A[x-3,y-3]=-c
                else:
                    for k in(0,1):
                        if pos[y][k]: b[x-3,k]=b[x-3,k]+c
    for i in range(N): A[i,i]=diag[i]
    X=A.solve(b)
    p=[(flint.arb(a),flint.arb(c)) for a,c in(pos[0],pos[1],pos[2])]+[(X[i,0],X[i,1]) for i in range(N)]
    out=[]
    for a,b_,c in T.F:
        out.append((p[b_][0]-p[a][0])*(p[c][1]-p[a][1])-(p[c][0]-p[a][0])*(p[b_][1]-p[a][1]))
    return out

if __name__=='__main__':
    names=sys.argv[1].split(','); sizes=[int(x) for x in sys.argv[2].split(',')]; tries=int(sys.argv[3]) if len(sys.argv)>3 else 60
    for name in names:
        for n in sizes:
            F=fam(name,n)
            F=[f for f in F if set(f)!={0,1,2}]
            n=max(max(f) for f in F)+1
            F=orient(F); assert len(F)==2*n-5
            T=Tri(n,F)
            cuts,D,worst=decompose(T,tries,1)
            L=lengths(cuts)
            nb=len([1 for f in T.nx])
            res=[]
            for eps in(flint.fmpq(1),flint.fmpq(1,4),flint.fmpq(1,16),flint.fmpq(1,64)):
                cond={e:eps**d/l for e,(l,d) in L.items()}
                a=areas(T,cond); m=min(float(x.mid().log()) if x>0 else float('nan') for x in a)
                vals=[flint.arb(c).log() for c in cond.values()]
                ra=max(float(x) for x in vals)-min(float(x) for x in vals)
                res.append(f"{-m/math.log(n):5.2f}/{ra/math.log(n):5.2f}")
            print(f"{name:7s} n={n:4d} rounds={D:3d} rounds/log2n={D/math.log2(n):4.2f} worst piece={worst:4.2f}  area exp/weight exp for eps=1,1/4,1/16,1/64: "+"  ".join(res),flush=True)
