"""Sections 3 to 6 and 8 of FIRST_PROOF.md, step by step, on random line forms. Most claims are asserts; the final answer is compared with the truth.
usage: full3.py seconds seed "(mlo,mhi)" "(nlo,nhi)" dang wide"""
import random,sys,time,collections
import networkx as nx
from worlds import rand_inst
from v3 import M,from_inst,mirror,normal,reach,bimodal,trace,isE
def bits(x): return [i for i in range(x.bit_length()) if x>>i&1]
def positions(m,f,clos):
    """events on the line: returns pos of ports, of ends, of the gaps s+ (s=0..m) and t- (t=1..m+1), and the points b (one in every interval)"""
    t=0;port={};end={};gp={};gm={};B=[]
    def nxt():
        nonlocal t;t+=1;return t
    gp[0]=nxt();B.append(nxt())
    for x in range(1,m+1):
        gm[x]=nxt();port[x]=nxt();gp[x]=nxt();B.append(nxt())
        for e in clos[x]: end[e]=nxt();B.append(nxt())
    gm[m+1]=nxt();return port,end,gp,gm,B
def enclosed(P,out,a,H):
    """is a enclosed by a cycle of the map H (set of nodes closed under reach, a not in it)?"""
    keep={e for e in P.E if not isE(e)}|{e for v in H for e,_ in out[v]}
    w=a;e=None
    while w not in H:
        if not out[w]: return False
        hit=[(e,b) for e,b in out[w]];e,w=hit[0]
    c=P.rot[w];j=c.index(e)
    while True:
        j-=1
        if c[j] in keep: break
    return all(isE(x) for _,x in trace(P,(w,c[j]),keep))
def worlds0(P,out):
    """worlds of a map without inner edges"""
    m=P.m;E=P.E;line={e for e in E if not isE(e)};W={};blind={};ws=[]
    def rec(I,bedges,start,s,t,Ls,Rs,parent):
        I=set(I);id=len(ws);w=dict(id=id,s=s,t=t,L=Ls,R=Rs,parent=parent,depth=0 if parent is None else ws[parent]['depth']+1);ws.append(w)
        keep=line|set(bedges)|{e for v in I for e,_ in out[v]}
        V=[];
        for v,_ in trace(P,start,keep):
            if v in I and v not in V: V.append(v)
        H=set();st=list(V)
        while st:
            v=st.pop()
            if v in H: continue
            H.add(v)
            for e,b in out[v]:
                if b in I: st.append(b)
                else: assert (b in Ls or b in Rs or (isinstance(b,int) and s<b<t)),'leaves the world elsewhere'
        w['V']=V;w['H']=H
        for v in H: W[v]=id
        w['ports']=sorted({b for v in H for _,b in out[v] if isinstance(b,int) and b not in Ls and b not in Rs})
        for p in w['ports']: assert p not in W; W[p]=id
        rest=I-H
        if not rest: return
        k2=line|set(bedges)|{e for v in H for e,_ in out[v]};key={};faces=[];groups=collections.defaultdict(set)
        for v in rest:
            x=v
            while x in rest: e,x=out[x][0]
            c=P.rot[x];j=c.index(e)
            while True:
                j-=1
                if c[j] in k2: break
            d=(x,c[j])
            if d not in key:
                fc=trace(P,d,k2)
                for y in fc: key[y]=len(faces)
                faces.append(fc)
            groups[key[d]].add(v)
        for n,g in groups.items():
            fc=faces[n];src=[i for i,(v,e) in enumerate(fc) if isE(e) and E[e][0]==v and isE(fc[i-1][1]) and E[fc[i-1][1]][0]==v]
            assert len(src)==1,'one apex';fc=fc[src[0]:]+fc[:src[0]];z=fc[0][0];assert z in H,'apex in H'
            for y in g:
                for e,b in out[y]: assert b in g or (b in {v for v,_ in fc} and b!=z),'edge to the apex or through a wall'
            if any(not isE(e) for _,e in fc):
                j=next(i for i,(v,e) in enumerate(fc) if not isE(e));k=max(i for i,(v,e) in enumerate(fc) if not isE(e))
                assert all(not isE(e) for _,e in fc[j:k+1]),'one line part'
                s2=fc[j][0];t2=fc[k+1][0];assert s<=s2<t2<=t
                Lw=[v for v,_ in fc[1:j+1]];Rw=[v for v,_ in fc[k+1:]]
                assert all(E[e][0]==v for v,e in fc[:j]) and all(E[e][1]==v for v,e in fc[k+1:]),'directed walls'
                assert not set(Lw)&set(Rw)
                rec(g,[e for _,e in fc if isE(e)],fc[0],s2,t2,set(Lw),set(Rw),id)
            else:
                j=next(i for i,(v,e) in enumerate(fc) if E[e][0]!=v);assert all(E[e][1]==v for v,e in fc[j:])
                Lw=[v for v,_ in fc[1:j+1]];Rw=[v for v,_ in fc[j:]][::-1]
                for y in g:
                    see=set();st=[y];hit=set()
                    while st:
                        x=st.pop()
                        if x in see: continue
                        see.add(x)
                        for e,b in out[x]: (st.append(b) if b in g else hit.add(b))
                    blind[y]=[x for x in Lw if x in hit][:1]+[x for x in Rw if x in hit][:1]
    rec([v for v in P.order if not isinstance(v,int)],[],(m,('I',0)),0,m+1,set(),set(),None)
    return W,blind,ws
def dreach(G):
    R={}
    if not nx.is_directed_acyclic_graph(G):                  # strong components are contracted (planar stays planar, one source stays one source)
        K=nx.condensation(G);S=dreach(K);mem=K.nodes(data='members');cl={c:set().union(*[mem[d] for d in S[c]]) for c in K}
        return {v:cl[c] for c in K for v in mem[c]}
    for v in reversed(list(nx.topological_sort(G))):
        R[v]={v}
        for u in G[v]: R[v]|=R[u]
    return R
def check1(G,what):
    if what=='right graph': assert nx.is_directed_acyclic_graph(G),what
    assert [v for v in G if G.in_degree(v)==0]==['x0'],(what,'one source',[v for v in G if G.in_degree(v)==0][:5])
    assert nx.check_planarity(nx.Graph(G))[0],(what,'planar')
def solve(P,pos,C):
    """P: map without inner edges. Returns rule(x) = set of b reported, for every node, and checks all claims"""
    port,end,gp,gm,B=pos;m=P.m;bimodal(P);R,out=reach(P);W,blind,ws=worlds0(P,out);res={}
    C['depth',max(w['depth'] for w in ws)]+=1
    for y,l in blind.items():
        assert l and all(x in W for x in l)
        r=0
        for x in l: r|=R[x]
        assert r==R[y],'blind'
    def below(G,ports,gaps):
        """arms of the given ports, gaps {node:position}, points b: joined to the innermost arm over them"""
        ev=[(port[e],0,e) for e in ports]+[(q,1,x) for x,q in gaps.items()]+[(q,2,q) for q in B];ev.sort(key=lambda t:t[0]);st=[]
        for q,k,x in ev:
            while st and end[st[-1]]<q: st.pop()
            p=st[-1] if st else 'x0'
            if k==0: G.add_edge(p,x);st.append(x)
            elif k==1: G.add_edge(p,x)
            else: G.add_edge(p,('b',x))
    arm=lambda e:[q for q in B if port[e]<q<end[e]]
    live=[n for n in W if not isinstance(n,int)]
    # ---- right graph
    U=nx.DiGraph();gaps={}
    for w in ws:
        x=('x',w['id']);gaps[x]=gp[w['s']];U.add_node(x)
        for v in w['V']: U.add_edge(x,v)
        for v in w['H']:
            for e,b in out[v]:
                if b not in w['L']: U.add_edge(v,b)
    RU=dreach(U);isp=lambda v:isinstance(v,int);rp={n:sorted(v for v in RU[n] if isp(v)) for n in U}
    for n in live: assert rp[n]==[e for e in bits(R[n]) if e>ws[W[n]]['s']],'right ports'
    for x,q in gaps.items(): assert all(port[e]>q for e in rp[x])
    ports=[p for p in W if isp(p)]
    l={e:min([q for x,q in gaps.items() if e in RU[x]],default=None) for e in ports}
    N={e:max([port[min(p for p in rp[y] if port[p]>end[e])] for y in live if e in RU[y] and any(port[p]>end[e] for p in rp[y])],default=None) for e in ports}
    K=nx.Graph();K.add_nodes_from(ports)
    for e in ports:
        for e2 in ports:
            if e!=e2 and l[e2] is not None and N[e] is not None and l[e2]<=end[e]<port[e2]<N[e]:
                assert port[e]<l[e2],'gap left of e';K.add_edge(e,e2)
    assert sum(nx.triangles(K).values())==0,'triangle'
    col=nx.greedy_color(K,'DSATUR') if K else {};k=max(col.values(),default=0)+1;C["colours",k]+=1;Q=[]
    for c in range(k):
        G=U.copy();below(G,[e for e in ports if col[e]==c],gaps)
        for e in ports:
            if G.in_degree(e)==0: G.remove_node(e)
        check1(G,'right graph');Q.append(dreach(G))
    right={}
    for n in live:
        if not rp[n]: right[n]=set();continue
        r=port[rp[n][-1]];F=max(end[e] for e in rp[n])
        right[n]={q for q in B if (q>r and q<F) or (q<r and any(('b',q) in S[n] for S in Q if n in S))}
        assert right[n]=={q for e in rp[n] for q in arm(e)},'right part'
    # ---- left graph
    Lg=nx.DiGraph();gaps={};par={};sub={};kids=collections.defaultdict(list)
    outs=lambda n,w:[e for e in P.rot[n] if P.E[e][0]==n and P.E[e][1] not in w['R']]
    for w in ws:
        root=('x',w['id']);gaps[root]=gm[w['t']];Lg.add_node(root)
        inside=w['H']|set(w['ports']);seen=set()
        def dfs(v):
            seen.add(v)
            if isp(v): return
            for e in outs(v,w):
                b=P.E[e][1]
                if b in inside and b not in seen: par[b]=(v,e);kids[v].append(b);dfs(b)
        for v in w['V']:
            if v not in seen: par[v]=(root,None);kids[root].append(v);dfs(v)
        assert seen>=w['H']
    sys.setrecursionlimit(10000)
    def subs(v):
        if v not in sub: sub[v]={v} if isp(v) else set().union(*[subs(u) for u in kids[v]])
        return sub[v]
    full=lambda v: v if isp(v) else ('F',v)
    for w in ws:
        for v in w['V']: Lg.add_edge(('x',w['id']),full(v))
        for v in w['H']:
            last=full(v);Lg.add_node(last);o=outs(v,w)
            for j in range(len(o)-1,-1,-1):
                b=P.E[o[j]][1];c=('c',v,j);Lg.add_edge(last,c);Lg.add_edge(c,full(b));last=c
                if par.get(b,(None,None))[1]==o[j]:
                    for e in sorted(subs(b),reverse=True):
                        c=('l',v,e);Lg.add_edge(last,c);last=c
                        if not isp(b): Lg.add_edge(c,('l',b,e))
    RL=dreach(Lg);lp={n:sorted(v for v in RL[full(n)] if isp(v)) for n in live}
    for n in live: assert lp[n]==[e for e in bits(R[n]) if e<ws[W[n]]['t']],'left ports'
    for x,q in gaps.items(): assert all(port[e]<q for e in RL[x] if isp(e))
    for v in Lg:
        if v[0:1]==('l',) if isinstance(v,tuple) else False: assert sorted(x for x in RL[v] if isp(x))==[e for e in lp[v[1]] if e<v[2]],'truncated node'
    G=Lg.copy();below(G,ports,gaps)
    for e in ports:
        if G.in_degree(e)==0: G.remove_node(e)
    check1(G,'left graph');RG=dreach(G);left={}
    ent=collections.defaultdict(list)
    for x,q in gaps.items():
        for v in RL[x]: ent[v].append(q)
    for n in live:
        g=min(ent[full(n)]);cov=[e for e in lp[n] if port[e]<g<end[e]];T=set()
        if not cov: S=RG[full(n)];lim=10**9
        else:
            g0=min(cov);lim=port[g0];T={q for q in arm(g0)}
            pa=[g0]
            while pa[-1] in par: pa.append(par[pa[-1]][0])
            on=[v for v in pa[::-1] if not(isinstance(v,tuple) and v[0]=='x') and v in (RUL:=reachset(out,n))]
            x=on[0];S=RG[('l',x,g0)] if not isp(x) else set()
            if not isp(x): assert sorted(v for v in RL[('l',x,g0)] if isp(v))==[e for e in lp[n] if e<g0],'start node'
            else: assert not [e for e in lp[n] if e<g0]
            C['left start truncated']+=1
        left[n]=T|{q for q in B if q<lim and ('b',q) in S}
        assert left[n]=={q for e in lp[n] for q in arm(e)},'left part'
    for n in live: assert right[n]|left[n]=={q for e in bits(R[n]) for q in arm(e)};res[n]=right[n]|left[n]
    for p in range(1,m+1): res[p]=set(arm(p))
    for y,l in blind.items(): res[y]=set().union(*[res[x] for x in l])
    return res
def reachset(out,n):
    s=set();st=[n]
    while st:
        v=st.pop()
        if v in s: continue
        s.add(v)
        for _,b in out[v]: st.append(b)
    return s
def whole(G,C): return whole_map(from_inst(G),G['f'],G['clos'],C)
def whole_map(P,f,clos,C):
    ans={};m=P.m;R,out=reach(P);pos=positions(m,f,clos);port,end,_,_,B=pos
    Qr=normal(P);Ql=normal(mirror(P));r=solve(Qr,pos,C);Qm=mirror(Ql);l=solve(Qm,pos,C);rep={}
    for a in P.order:
        if a<=m: continue
        D=reachset(out,a)-{a};rep[a]=a
        for z in D:
            if z>m and enclosed(P,out,a,reachset(out,z)): rep[a]=rep[z];C['pocketed']+=1;break
        assert R[rep[a]]==R[a],'pocket'
        x=rep[a];got=r[Qr.full[x]]|l[Ql.full[x]];C['points']+=1
        assert got=={q for e in bits(R[a]) for q in B if port[e]<q<end[e]},('whole',a,x);ans[a]=got
    return ans,B
if __name__=='__main__':
    T=float(sys.argv[1]);seed=int(sys.argv[2]);rng=random.Random(seed);mr=eval(sys.argv[3]);nr=eval(sys.argv[4]);dang=float(sys.argv[5]);wide=float(sys.argv[6]);C=collections.Counter();t0=time.time();bad=collections.Counter()
    while time.time()-t0<T:
        G=rand_inst(rng.randint(*mr),rng.randint(*nr),rng,dang,wide);C['maps']+=1
        try: whole(G,C)
        except AssertionError as e:
            bad[str(e)[:60]]+=1
            if sum(bad.values())<=2: print('BAD',e,G['out'],G['f'],'m',G['m'])
    print(dict(sorted(C.items(),key=str)),'BAD',dict(bad))
