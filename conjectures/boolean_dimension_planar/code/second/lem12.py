"""Independent test of sections 0-2: Lemma 1 on random planar posets; Lemma 2 with the cell rule on every form (A,B) that arises and on direct ones;
the cut along T and T' gives a line form (genus checked) whose answer, computed by ref.whole, is the tree relation; then the whole order of P is put together."""
import random,sys,time,collections,itertools
import networkx as nx
import ref
from ref import Map,genus_ok,setline,isline,reachall,isp
def rnd_dag(n,rng):
    """random planar graph (greedy random edges or stacked triangulation), random acyclic orientation"""
    G=nx.Graph();G.add_nodes_from(range(n))
    if rng.random()<.5:
        t=[(0,1,2)];G.add_edges_from([(0,1),(1,2),(0,2)]);t.append((0,2,1))
        for v in range(3,n):
            i=rng.choice([rng.randrange(len(t)),len(t)-1]);a,b,c=t.pop(i);G.add_edges_from([(v,a),(v,b),(v,c)]);t+=[(a,b,v),(b,c,v),(a,c,v)]
        p=rng.choice([.5,.7,.85,1]);G.remove_edges_from([e for e in list(G.edges) if rng.random()>p])
    else:
        P=[(i,j) for i in range(n) for j in range(i)];rng.shuffle(P);miss=0
        for e in P:
            G.add_edge(*e)
            if not nx.check_planarity(G)[0]: G.remove_edge(*e);miss+=1
            if miss>rng.choice([5,40]): break
    o=list(range(n));rng.shuffle(o);h={v:i for i,v in enumerate(o)}
    return nx.DiGraph([(a,b) if h[a]<h[b] else (b,a) for a,b in G.edges])
def orders(D): return {v:nx.descendants(D,v)|{v} for v in D}
def lemma1(P):
    """P: transitively reduced digraph (cover graph upwards), connected. returns Q', Q'' (form (A,B); Q'' upside down) built by contraction"""
    U=orders(P);below={v:{u for u in P if v in U[u]} for v in P};z=next(v for v in P if P.in_degree(v)==0)
    lay=[set(U[z])];used=set(U[z])
    while len(used)<len(P):
        s=set()
        for v in lay[-1]: s|=(below[v] if len(lay)%2==1 else U[v])
        s-=used;assert s;lay.append(s);used|=s
    Q1=nx.MultiDiGraph();Q2=nx.MultiDiGraph()
    Q1.add_node('x0');Q2.add_node('x0')
    for i in range(1,len(lay)+1):
        Q=Q1 if i%2 else Q2;low=set().union(*lay[:i-1]);keep=lay[i-1]|(lay[i] if i<len(lay) else set())
        if i==1: Q.add_edge('x0',z)
        elif i%2==0 or True:
            assert nx.is_connected(P.to_undirected().subgraph(low))
        for a,b in P.edges:
            if a in keep and b in keep: Q.add_edge(a,b)
            elif a in low and b in keep: assert i%2==1 and b in lay[i-1];Q.add_edge('x0',b)
            elif b in low and a in keep: assert i%2==0 and a in lay[i-1];Q.add_edge(a,'x0')
    for v in lay[0]: Q2.add_edge(v,'x0')
    return Q1,Q2.reverse(),U
def embed(Q):
    """multigraph -> Map with rotation (parallel edges next to each other in opposite orders)"""
    ok,em=nx.check_planarity(nx.Graph(Q.to_undirected()));assert ok,'planar'
    m=Map();num={}
    par=collections.defaultdict(list)
    for i,(a,b,_) in enumerate(Q.edges(keys=True)): par[frozenset((a,b))].append(i);m.E[('e',i)]=(a,b);m.kind[('e',i)]='D'
    rk={v:i for i,v in enumerate(Q)}
    for v in Q:
        c=[]
        for w in (list(em.neighbors_cw_order(v))[::-1] if len(em[v]) else []):
            l=par[frozenset((v,w))];c+=[('e',i) for i in (l if rk[v]<rk[w] else l[::-1])]
        m.rot[v]=c
    genus_ok(m,'embedding');return m
def form(m,C,rng):
    """m: Map of the form (A,B) with source 'x0'. Checks Lemma 2 and the line forms; returns the relation computed by the text's rule"""
    R=reachall(m,list(m.rot));B=R['x0'];A=set(m.rot)-B
    assert not m.ins('x0')
    for a in A: assert R[a]&B
    rep={};rf=rng.randrange(len(m.rot['x0']))
    N={a:{m.E[e][1] for x in R[a]&A for e in m.outs(x) if m.E[e][1] in B} for a in A}
    data={}
    for side in 'lr':
        first={};last={};par={};cont=[];tree=set()
        def go(v,e):
            first[v]=len(cont);cont.append((v,'start'));c=m.rot[v]
            if e is None: s=c[rf:]+c[:rf]                 # ccw from the reference
            else: i=c.index(e);s=c[i+1:]+c[:i]
            if side=='l': s=s[::-1]                       # clockwise
            for g in s:
                a,b=m.E[g]
                if a==v:
                    if b not in first: par[b]=v;tree.add(g);go(b,g)
                elif a in A: cont.append((v,g))
            last[v]=len(cont);cont.append((v,'end'))
        go('x0',None);assert set(first)==B
        # contour in the order of the search; for T' the text reads it backwards
        data[side]=(first,last,par,cont,tree)
    res={a:set() for a in A}
    for side in 'lr':
        first,last,par,cont,tree=data[side]
        # cut along T: ports = entries (v,g) of the contour. For T' mirror the map, so the contour is again read from left to right
        ents=[i for i,(v,g) in enumerate(cont) if g not in('start','end')]
        for half in 'RL':
            # left end of the line = start of the contour; the search runs clockwise round T with the plane on its left... orientation is found by the genus check
            pts=ents if half=='R' else ents[::-1]
            q=Map();pn={cont[i][1]:('p',k+1) for k,i in enumerate(pts)}
            for a in A: q.rot[a]=[('e',e) for e in m.rot[a]]
            for a in A:
                for e in m.outs(a): b=m.E[e][1];q.E[('e',e)]=(a,b if b in A else pn[e]);q.kind[('e',e)]='D'
            for e,p in pn.items(): q.rot[p]=[('e',e)]
            # T: contour left-to-right seen with A above the line keeps the orientation of the plane; each mirror turns it
            flip=(side=='r')^(half=='L')
            if flip: q.rot={v:c[::-1] for v,c in q.rot.items()}
            q.rot['lo']=[];q.rot['hi']=[];setline(q,['lo']+[('p',k+1) for k in range(len(pts))]+['hi']);genus_ok(q,'line form')
            LN=ref.Line(len(pts),rng);LN.f={};b=[];big=len(cont)+1
            # positions: port k at k; ends and points b between, in contour order
            val={i:k+1 for k,i in enumerate(pts)}
            def place(i,k,frac):   # a position in the contour index i (not a port)
                j=sum(1 for p in pts if (p<i if half=='R' else p>i));return j
            ev=[]
            for k,i in enumerate(pts):
                t=cont[i][0];e=last[t] if half=='R' else first[t];ev.append((e if half=='R' else -e,1,-k,('p',k+1)))
            for t in B: ev.append((first[t]+.5 if half=='R' else -first[t]-.5,0,0,t))
            ev.sort(key=lambda t:t[:3]);cnt=collections.Counter();bl=[];idx={}
            for x,kind,_,w in ev:
                j=sum(1 for p in pts if (p<x if half=='R' else -p<x));cnt[j]+=1;y=j+.1+.8*cnt[j]/(len(ev)+2)
                if kind: LN.f[w]=y
                else: idx[w]=len(bl);bl.append(y)
            LN.b=bl
            for p in LN.f: assert LN.f[p]>LN.pos[p]
            ps=sorted(LN.f,key=lambda p:p[1])
            for i,p in enumerate(ps):
                for r in ps[i+1:]: assert not LN.pos[r]<LN.f[p]<LN.f[r],'arms nested or disjoint'
            if pts:
                r,_=ref.whole(q,len(pts),rng,C,LN=LN,brute=0)
                inv={i:t for t,i in idx.items()}
                for a in A: res[a]|={inv[i] for i in r[a]}
        anc=lambda b,par=par:set(iter_anc(par,b))
        tr={a:{b for b in B if anc(b)&N[a]} for a in A}
        data[side]+=(tr,anc)
    for a in A: assert res[a]==data['l'][5][a]|data['r'][5][a],'tree relation = line forms'
    # Lemma 2
    for a in A:
        reach=R[a]&B;S=[s for s in reach if not any(u!=s and s in R[u] for u in reach)];assert set(S)<=N[a]
        four=set()
        for side in 'lr': o=sorted(S,key=lambda s:data[side][0][s]);data[side]+=();four|={o[0],o[-1]}
        for b in reach:
            C['pairs']+=1
            if any(s in data[x][6](b) for s in S for x in 'lr'): C['pairs by trees']+=1;continue
            C['pairs by the four']+=1
            if len(S)>2: C['pairs by the four, |S|>2']+=1
            for s in S:
                if b in R[s]:
                    assert s in four,'Lemma 2'
                    for x in 'lr':
                        o=sorted(S,key=lambda s:data[x][0][s]);f=data[x][0];k=sum(1 for t in o if f[t]<f[b]);cell={o[k-1],o[k]} if 0<k<len(o) else {o[0],o[-1]}
                        assert s in cell,'cell rule'
            
        res[a]|=set().union(*[R[s] for s in four]);assert res[a]==reach,'Lemma 2 total'
    return A,B,res,R
def iter_anc(par,b):
    while b is not None: yield b;b=par.get(b)
if __name__=='__main__':
    sys.setrecursionlimit(5000)
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));lo,hi=int(sys.argv[3]),int(sys.argv[4]);C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        D=rnd_dag(rng.randint(lo,hi),rng)
        if D.number_of_nodes()<2: continue
        try:
            P=nx.transitive_reduction(D);comps=[P.subgraph(c).copy() for c in nx.weakly_connected_components(P)];C['posets']+=1
            for c in comps:
                Q1,Q2,U=lemma1(c);rel=set();C['layers %d'%0]+=0
                for Q,rv in ((Q1,0),(Q2,1)):
                    m=embed(Q);A,B,res,R=form(m,C,rng);C['forms']+=1
                    for x in m.rot:
                        s=(R[x]&B if x in B else (R[x]&A)|res[x])-{x,'x0'}
                        if x=='x0': continue
                        rel|={(y,x) if rv else (x,y) for y in s}
                assert rel=={(x,y) for x in c for y in U[x] if x!=y},'Lemma 1: whole order'
        except AssertionError as e:
            bad[str(e)[:70]]+=1
            if sum(bad.values())<=2:
                import traceback;traceback.print_exc()
    print({k:v for k,v in sorted(C.items()) if not k.startswith('depth')},'deepest',max([int(k[6:]) for k in C if k.startswith('depth')],default=0),'BAD',dict(bad))
