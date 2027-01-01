"""Independent test of Lemma 11, written from the text of section 7 only. Numbers are ranks 1..3n."""
import random,sys,time,collections,itertools
INF=10**9
def family(n,rng,bias):
    """random family: insert triples one by one; l and f uniformly (or far, or near) among the places that keep J and A laminar"""
    q=[]
    for v in range(n):
        g=rng.randrange(len(q)+1)
        def places(step,kinds):
            ok=[g];open_=set();i=g
            while 0<=(i-1 if step<0 else i)<len(q) and (i>0 if step<0 else i<len(q)):
                u,k=q[i-1] if step<0 else q[i]
                i+=step
                if k in kinds: open_^={u}
                if not open_: ok.append(i)
            return ok
        L=places(-1,'lm');F=places(1,'mf')
        def pick(P): return P[min(int(len(P)*rng.random()**bias),len(P)-1)]
        a,b=pick(L),pick(F);q=q[:a]+[(v,'l')]+q[a:g]+[(v,'m')]+q[g:b]+[(v,'f')]+q[b:]
    l,m,f=[0]*n,[0]*n,[0]*n
    for i,(v,k) in enumerate(q): {'l':l,'m':m,'f':f}[k][v]=i+1
    return l,m,f
def crossing(a,b,c,d): return a<c<b<d or c<a<d<b
def c1(ns,arcs):
    """(C1): 3-colour slots 0..ns-1 with non-crossing arcs by the induction of the text"""
    E={(min(a),max(a)) for a in arcs if a[0]!=a[1]}
    for x,y in itertools.combinations(E,2): assert not crossing(*x,*y),'C1 arcs cross'
    nb=collections.defaultdict(set)
    for a,b in E: nb[a].add(b);nb[b].add(a)
    left=set(range(ns));order=[]
    while left:
        v=next((v for v in sorted(left) if len(nb[v]&left)<=2),None);assert v is not None,'C1 degree';left.discard(v);order.append(v)
    col={}
    for v in order[::-1]: col[v]=min({0,1,2}-{col[w] for w in nb[v] if w in col})
    return col
def slotter(cuts):
    cuts=sorted(cuts);import bisect
    def s(x): assert x not in cs,'end on a cut point';return bisect.bisect(cuts,x)
    cs=set(cuts);return s,len(cuts)+1
def mir(l,m,f): return [-x for x in f],[-x for x in m],[-x for x in l]
def edge(l,m,f,u,v): return m[u]<l[v]<f[u]<m[v]
def c2(l,m,f,W,p,sig):
    """(C2) for f(w)<sig"""
    P={p[w] for w in W}
    for w in W: assert f[w]<sig and l[p[w]]<sig<f[p[w]] and edge(l,m,f,w,p[w]),'C2 w -> p'
    s1,n1=slotter({m[x] for x in P if m[x]<sig});s2,n2=slotter({m[x] for x in P if m[x]<sig}|{l[x] for x in P})
    for w in W:
        assert s1(m[w])==s1(f[w]),'C2 long slot'
        for x in P:
            if l[w]<l[x]<m[w]: assert l[w]<m[x]<m[w] and m[x]<sig
    h1=c1(n1,[(s1(l[w]),s1(m[w])) for w in W]);h2=c1(n2,[(s2(m[w]),s2(f[w])) for w in W])
    return {w:(h1[s1(m[w])],h2[s2(m[w])]) for w in W}
def pieces(l,m,f,S,C,eq=True):
    """(ii),(iii): pieces, classes of ~ and of the second relation, forest, depths. eq=False leaves the second half of the second relation out"""
    import bisect
    pts=sorted(x[s] for s in S for x in(l,m,f));k=len(pts);num=lambda x:bisect.bisect(pts,x)%k       # the two outermost pieces are piece 0
    mid=lambda i:(pts[i-1]+pts[i])/2 if i else pts[0]-1
    def A(x): return ('A',frozenset(s for s in S if m[s]<x<f[s]))
    def J(x):
        js=[v for v in S if l[v]<x<m[v]]
        return ('J',frozenset(js),frozenset((s,v) for v in js for s in S if eq and edge(l,m,f,s,v) and f[s]<x))
    assert A(pts[0]-1)==A(pts[-1]+1) and J(pts[0]-1)==J(pts[-1]+1),'outer piece'
    E=[(A(mid(i)),J(mid(i))) for i in range(k)];adj=collections.defaultdict(list)
    for i,(a,b) in enumerate(E): adj[a].append((b,i));adj[b].append((a,i))
    d={};rs=list(adj);random.shuffle(rs)
    for r in rs:
        if r in d: continue
        d[r]=0;st=[r];es=0
        for x in st:
            for y,_ in adj[x]:
                es+=1
                if y not in d: d[y]=d[x]+1;st.append(y)
        assert es//2==len(st)-1,'(iii) forest'
    C['forests']+=1;C['trees in the forests']+=sum(1 for v in d.values() if v==0);C['pieces']+=k
    return num,E,[min(d[a],d[b]) for a,b in E]
def w3colour(l,m,f,S,W3,N,C,mod=3,eq=True):
    for w in W3: assert any(l[w]<m[q]<m[w] and f[q]>f[w] for q in S),'(i)'
    num,E,dep=pieces(l,m,f,S,C,eq)
    for u in W3:
        for w in N[u]&W3:
            if m[u]<m[w]:
                a,b,c=num(m[u]),num(f[u]),num(m[w]);C['edges inside W3']+=1
                assert a!=b,'(iv) first two differ';assert b!=c,'(iv) last two differ';assert a!=c
                assert E[a][0]==E[b][0],'(iv) ~';assert E[b][1]==E[c][1],'(iv) second relation'
                C['depth difference %+d'%(dep[c]-dep[a])]+=1
    return {w:dep[num(m[w])]%mod for w in W3}
def c3(l,m,f,S,W,p,N,C,mod=3):
    cuts={x[s] for s in S for x in(l,m,f)};sl,ns=slotter(cuts);srt=sorted(cuts);col={}
    has=lambda a,b:any(a<x<b for x in cuts)
    cl={w:(has(l[w],m[w]),has(m[w],f[w])) for w in W}
    for w in W: C['W'+str({(0,0):0,(1,0):1,(0,1):2,(1,1):3}[tuple(map(int,cl[w]))])]+=1
    if p is not None:
        gr=collections.defaultdict(list)
        for w in W:
            if cl[w]==(False,False):
                i=sl(m[w]);b=srt[i] if i<len(srt) else None;a=srt[i-1] if i>0 else None;x=p[w]
                if b is not None and l[x]<b<f[x]: gr[i,'b',b].append(w)
                else: assert a is not None and l[x]<a<f[x],'W0: a or b in the span of p';gr[i,'a',a].append(w)
        for (i,t,sg),g in gr.items():
            r=c2(l,m,f,g,p,sg) if t=='b' else c2(*mir(l,m,f),g,p,-sg)
            for w in g: col[w]=(0,t)+r[w]
    for k,(L,Mm,F),kind in((1,(l,m,f),(True,False)),(2,mir(l,m,f),(False,True))):
        g=[w for w in W if cl[w]==kind]
        if g:
            s,nn=slotter({x for x in cuts} if k==1 else {-x for x in cuts});h=c1(nn,[(s(L[w]),s(Mm[w])) for w in g])
            for w in g: col[w]=(k,h[s(Mm[w])])
    W3={w for w in W if cl[w]==(True,True)}
    if not W3: pieces(l,m,f,S,C)
    if W3:
        for w,x in w3colour(l,m,f,S,W3,N,C,mod).items(): col[w]=(3,x)
    for w in col:
        for u in N[w]:
            if u in col: assert col[u]!=col[w],('C3 proper',col[w][0])
    return col
def one(l,m,f,rng,C,mod=3):
    n=len(l);V=range(n)
    for u,v in itertools.combinations(V,2): assert not crossing(l[u],m[u],l[v],m[v]) and not crossing(m[u],f[u],m[v],f[v]),'generator'
    N={v:set() for v in V}
    for u in V:
        for v in V:
            if edge(l,m,f,u,v): N[u].add(v);N[v].add(u)
    for u in V:
        for v in N[u]: assert not N[u]&N[v],'C0'
    seen=set();full={}
    for r in V:
        if r in seen: continue
        lay=[{r}];seen.add(r)
        while lay[-1]:
            lay.append({y for x in lay[-1] for y in N[x]}-seen);seen|=lay[-1]
        lay.pop();C['layers %d'%len(lay)]+=1
        for i,L in enumerate(lay):
            if i<2:
                for v in L: full[v]=(i%2,'s')
                for v in L: assert not N[v]&L
            else:
                S=set().union(*lay[:i-1]);p={w:next(iter(N[w]&lay[i-1])) for w in L}
                for w,c in c3(l,m,f,S,L,p,N,C,mod).items(): full[w]=(i%2,c)
    used=set()
    for u in V:
        assert u in full
        for v in N[u]: assert full[u]!=full[v],'Lemma 11'
    C['most colours']=max(C['most colours'],len(set(full.values())))
    # (C3) with any connected S: classes 1-3 need no p
    for _ in range(3):
        r=rng.choice([v for v in V if N[v]] or [0]);S={r};k=rng.randint(1,n)
        while len(S)<k:
            b=list({y for x in S for y in N[x]}-S)
            if not b: break
            S.add(rng.choice(b))
        W={w for w in V if w not in S and not N[w]&S};C['free S']+=1
        if W:
            q={w:next((x for x in N[w] if N[x]&S),None) for w in W};A={w for w in W if q[w] is not None}
            c3(l,m,f,S,W,None,N,C,mod)
            if A: c3(l,m,f,S,A,q,N,C,mod)
    return full
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));lo,hi=int(sys.argv[3]),int(sys.argv[4]);mod=int(sys.argv[5]) if len(sys.argv)>5 else 3;C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        fam=family(rng.randint(lo,hi),rng,rng.choice([.3,.5,1,2]));C['families']+=1
        try: one(*fam,rng,C,mod)
        except AssertionError as e:
            bad[str(e)]+=1
            if sum(bad.values())<2: import traceback;traceback.print_exc();print(fam)
    print(dict(sorted(C.items())),'BAD',dict(bad))
