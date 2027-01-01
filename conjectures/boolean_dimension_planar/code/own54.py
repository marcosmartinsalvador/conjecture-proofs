# Section 7 of PROOF.md (the colouring lemma), followed step by step. Every claim is an assert; the colouring is checked edge by edge.
# A family is a list of triples (l, m, f); u -> v iff m(u) < l(v) < f(u) < m(v).
# Usage: python3 own54.py SECONDS SEED SIZE
import sys,random,time,collections,bisect
def rand(n,rng,pf,pl):
    # build word left to right; symbols: ('l'),('e'),('f'); stacks
    pos=0;openl=0;left=n;stackA=[];stackL=[];l={};f={};e=[]
    L=n # number of l still to place
    placed=0;k=0
    while k<n or stackA:
        ch=[]
        if stackL: ch.append('e')
        if L>0: ch.append('l')
        if stackA: ch.append('f')
        w=[{'e':1.0,'l':pl,'f':pf}[c] for c in ch]
        c=rng.choices(ch,w)[0]
        if c=='l': stackL.append(pos);L-=1
        elif c=='e': l[k]=stackL.pop();e.append(pos);stackA.append(k);k+=1
        else: f[stackA.pop()]=pos
        pos+=1
    return [(l[i],e[i],f[i]) for i in range(n)]
def dirs(t):
    n=len(t);I=[[] for _ in t];O=[[] for _ in t]
    for i in range(n):
        for j in range(i+1,n):
            if t[i][1]<t[j][0]<t[i][2]<t[j][1]: O[i].append(j);I[j].append(i)
    return I,O      # I[j] increasing e: outermost arm first ; O[i]: J arcs around f(i): outermost = largest e' 
def out3(m,arcs):
    """3-colour a graph on 0..m-1 whose arcs (a<b) do not cross; asserts that they do not."""
    E=sorted({(min(a,b),max(a,b)) for a,b in arcs if a!=b})
    st=[]
    for a,b in sorted(E,key=lambda e:(e[0],-e[1])):
        while st and st[-1][1]<=a: st.pop()
        assert not st or b<=st[-1][1],'arcs cross'
        st.append((a,b))
    nb=collections.defaultdict(set)
    for a,b in E: nb[a].add(b);nb[b].add(a)
    g={k:set(v) for k,v in nb.items()};q=[k for k in g if len(g[k])<=2];order=[];seen=set()
    while q:
        x=q.pop()
        if x in seen: continue
        seen.add(x);order.append(x)
        for y in g[x]:
            g[y].discard(x)
            if len(g[y])<=2 and y not in seen: q.append(y)
    assert len(order)==len(nb)
    c={}
    for x in reversed(order): c[x]=min({0,1,2}-{c[y] for y in nb[x] if y in c})
    return lambda i:c.get(i,0)
def slotter(cuts):
    cuts=sorted(cuts);return (lambda x:bisect.bisect_left(cuts,x)),len(cuts)+1
def side(t,W,par,sig):
    """W: triples ending before sig, par[w] alive at sig. 9 colours."""
    for w in W:
        p=par[w];assert t[w][2]<sig and t[p][0]<sig<t[p][2] and t[w][1]<t[p][0]<t[w][2]<t[p][1]
    P={par[w] for w in W};PA=[p for p in P if t[p][1]<sig]
    s1,m1=slotter([t[p][1] for p in PA]);s2,m2=slotter([t[p][1] for p in PA]+[t[p][0] for p in P])
    for w in W: assert s1(t[w][1])==s1(t[w][2]) and s2(t[w][1])!=s2(t[w][2])
    h1=out3(m1,[(s1(t[w][0]),s1(t[w][1])) for w in W]);h2=out3(m2,[(s2(t[w][1]),s2(t[w][2])) for w in W])
    return {w:(h1(s1(t[w][1])),h2(s2(t[w][1]))) for w in W}
def mirror(t,M): return [(M-f,M-e,M-l) for l,e,f in t]
def tree(t,S,O):
    """pieces of the plane cut by the curves of S and the line; returns block->(upper,lower) and depth of blocks; asserts a forest"""
    cuts=sorted(x for s in S for x in t[s]);m=len(cuts)+1
    SS=set(S);up=[];lo=[]
    for b in range(m):
        x=(cuts[b-1]+.5) if b else -1
        J=[s for s in S if t[s][0]<x<t[s][1]];v=max(J,key=lambda s:t[s][0]) if J else None
        cnt=0 if v is None else sum(1 for s in S if v in O[s] and t[s][2]<x)
        A=[s for s in S if t[s][1]<x<t[s][2]];w=max(A,key=lambda s:t[s][1]) if A else None
        up.append(('u',v,cnt));lo.append(('l',w))
    nb=collections.defaultdict(list)
    for b in range(m): nb[up[b]].append((lo[b],b));nb[lo[b]].append((up[b],b))
    # the two outer blocks are one piece of the closed line
    nb[up[0]]=[z for z in nb[up[0]] if z[1]!=m-1] if m>1 else nb[up[0]]
    nb[lo[0]]=[z for z in nb[lo[0]] if z[1]!=m-1] if m>1 else nb[lo[0]]
    assert up[0]==up[-1] and lo[0]==lo[-1]
    dep={};seen=set();ed=0
    for r in list(nb):
        if r in seen: continue
        seen.add(r);st=[(r,0)]
        while st:
            x,d=st.pop()
            for y,b in nb[x]:
                if b in dep: continue
                dep[b]=d;assert y not in seen,'cycle';seen.add(y);st.append((y,d+1))
    dep[m-1]=dep[0]
    return cuts,up,lo,dep
def colour(t,rng,st):
    n=len(t);I,O=dirs(t);a=[set(I[i])|set(O[i]) for i in range(n)];M=3*n
    adjd=[set(x) for x in O];col={};left=set(range(n))
    while left:
        r=rng.choice(sorted(left));lay=[[r]];d={r:0}
        while lay[-1]:
            nx=[]
            for x in lay[-1]:
                for y in a[x]:
                    if y not in d: d[y]=len(lay);nx.append(y)
            lay.append(nx)
        left-=set(d)
        for k,L in enumerate(lay[:-1]):
            if k<2:
                for w in L: col[w]=(k%2,'Z',0)
                continue
            S=[x for q in lay[:k-1] for x in q];cuts,up,lo,dep=tree(t,S,O);s,m=slotter(cuts);inb=set(lay[k-2])
            Z0=[];Z1=[];Z2=[];B=[]
            for w in L:
                j=s(t[w][0])!=s(t[w][1]);A=s(t[w][1])!=s(t[w][2]);(B if j and A else Z1 if j else Z2 if A else Z0).append(w)
            st['Z0']+=len(Z0);st['Z1']+=len(Z1);st['Z2']+=len(Z2);st['B']+=len(B)
            h=out3(m,[(s(t[w][0]),s(t[w][1])) for w in Z1])
            for w in Z1: col[w]=(k%2,'1',h(s(t[w][1])))
            h=out3(m,[(s(t[w][1]),s(t[w][2])) for w in Z2])
            for w in Z2: col[w]=(k%2,'2',h(s(t[w][1])))
            for w in B: col[w]=(k%2,'B',dep[s(t[w][1])]%3)
            R=collections.defaultdict(list);Le=collections.defaultdict(list);pr={};pl={}
            for w in Z0:
                F=s(t[w][1]);ok=False
                for p in a[w]:
                    if d[p]==k-1 and a[p]&inb:
                        if F<len(cuts) and t[p][0]<cuts[F]<t[p][2]: R[F].append(w);pr[w]=p;ok=True
                        elif F>0 and t[p][0]<cuts[F-1]<t[p][2]: Le[F].append(w);pl[w]=p;ok=True
                        else: raise AssertionError('parent not alive')
                        break
                assert ok
            for F,W in R.items():
                for w,c in side(t,W,pr,cuts[F]).items(): col[w]=(k%2,'R',c)
            tm=mirror(t,M)
            for F,W in Le.items():
                for w,c in side(tm,W,pl,M-cuts[F-1]).items(): col[w]=(k%2,'L',c)
    for u in range(n):
        for v in O[u]: assert col[u]!=col[v],('BAD',u,v,col[u],t)
    return len(set(col.values())),max(d.values())
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));n0=int(sys.argv[3]);st=collections.Counter();t0=time.time();mx=0;md=0
    while time.time()-t0<T:
        n=rng.randint(max(3,n0//3),n0);t=rand(n,rng,rng.choice([.3,.6,1,1.5]),rng.choice([.3,.6,1,1.5,3]))
        c,d=colour(t,rng,st);st['n']+=1;mx=max(mx,c);md=max(md,d)
    print(n0,dict(st),'colours used',mx,'layers',md)
