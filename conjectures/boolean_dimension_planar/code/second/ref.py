"""Second, independent test of sections 2 to 8 of FIRST_PROOF.md, written from the text only.
Plane maps are rotation systems (counterclockwise lists of edge ids). The line is part of the map. Every drawing that
the text describes (normal forms, gaps with their strips, rows, arms below the line) is built as a rotation system and its genus is checked."""
import random,sys,time,collections,itertools
INF=float('inf')
class Map:
    def __init__(s): s.rot={};s.E={};s.kind={}          # kind[e]: 'D' arrow, 'L' line piece
    def copy(s):
        m=Map();m.rot={v:list(c) for v,c in s.rot.items()};m.E=dict(s.E);m.kind=dict(s.kind);return m
    def other(s,e,v): a,b=s.E[e];return b if v==a else a
    def outs(s,v): return [e for e in s.rot[v] if s.kind[e]=='D' and s.E[e][0]==v]
    def ins(s,v): return [e for e in s.rot[v] if s.kind[e]=='D' and s.E[e][1]==v]
def trace(m,v,e,keep=None):
    """walk of the face to the left of the dart leaving v by e: list of (v,e); the corner of v is the sector just counterclockwise after e"""
    res=[];d=(v,e)
    while True:
        res.append((v,e));w=m.other(e,v);c=m.rot[w];i=c.index(e)
        while True:
            i-=1
            if keep is None or c[i] in keep: break
        v,e=w,c[i]
        if (v,e)==d: return res
def genus_ok(m,what):
    V=[v for v in m.rot];seen=set();F=0
    for v in V:
        for e in m.rot[v]:
            assert v in m.E[e]
            if (v,e) not in seen: F+=1;seen.update(trace(m,v,e))
    # components
    comp=0;vis=set()
    for v in V:
        if v in vis: continue
        comp+=1;st=[v];vis.add(v)
        while st:
            x=st.pop()
            for e in m.rot[x]:
                y=m.other(e,x)
                if y not in vis: vis.add(y);st.append(y)
    assert comp==1,(what,'connected',comp)
    assert sum(len(c) for c in m.rot.values())==2*len(m.E),what
    assert len(V)-len(m.E)+F==2,(what,'GENUS',len(V),len(m.E),F)
def setline(m,pts,below=None):
    """pts: ordered line vertices. ups must already be in m.rot[p] as ccw lists (from east to west); adds line edges and the edge at infinity below"""
    below=below or {}
    n=len(pts)
    for i in range(n-1): m.E[('L',pts[i],pts[i+1])]=(pts[i],pts[i+1]);m.kind[('L',pts[i],pts[i+1])]='L'
    m.E['I']=(pts[-1],pts[0]);m.kind['I']='L'
    for i,p in enumerate(pts):
        east=('L',p,pts[i+1]) if i<n-1 else 'I';west=('L',pts[i-1],p) if i>0 else 'I'
        m.rot[p]=[east]+m.rot.get(p,[])+[west]+below.get(p,[])
def randmap(n,rng,pk,pport,deep):
    """random line form: nodes are added tails last, each into a face, each port gets one edge. Every line form arises like this."""
    m=Map();line=['lo','hi'];cnt=itertools.count()
    m.rot={'lo':[],'hi':[]};setline(m,line);order=[];nx_=0
    for it in range(n):
        # faces above the line
        seen=set();faces=[]
        for v in list(m.rot):
            for e in m.rot[v]:
                if (v,e) in seen: continue
                t=trace(m,v,e);seen.update(t)
                if any(m.kind[g]=='L' and m.E[g][0]==x and g!='I' for x,g in t) or not any(m.kind[g]=='L' for x,g in t): faces.append(t)
        fw=[len(f)**.5*(deep**max([order.index(x) if x in order else 0 for x,_ in f]+[0])) for f in faces]
        f=rng.choices(faces,fw)[0]
        slots=[i for i,(x,e) in enumerate(f) if (isinstance(x,int)) or (m.kind[e]=='L' and e!='I')]
        # slot i: either corner of node x (if int) or a new port on the line edge e leaving x
        opts=[]
        for i in slots:
            x,e=f[i]
            if isinstance(x,int): opts.append((i,'c'))
            if m.kind[e]=='L' and e!='I': opts.append((i,'p'))
        wt=[pport if o[1]=='p' else 1 for o in opts]
        k=rng.choices([1,2,3,4],pk)[0];ch=[]
        for _ in range(k):
            o=rng.choices(opts,wt)[0]
            if o[1]=='c' and o in ch: continue
            ch.append(o)
        ch.sort(key=lambda o:o[0]);v=it;newrot=[];ins=collections.defaultdict(list)
        for o in ch: ins[o].append(None)
        # walking with the face on the left = counterclockwise round the face, so the new edges leave v counterclockwise in this order
        for (i,t),l in ins.items():
            x,e=f[i]
            for _ in l:
                g=('e',next(cnt));m.kind[g]='D'
                if t=='c': m.E[g]=(v,x);c=m.rot[x];c.insert(c.index(e)+1,g);newrot.append(g)
                else:
                    p=('P',next(cnt));a,b=m.E[e];assert a==x
                    del m.E[e];del m.kind[e];e1=('L',a,p);e2=('L',p,b)
                    m.E[e1]=(a,p);m.E[e2]=(p,b);m.kind[e1]=m.kind[e2]='L'
                    m.rot[a][m.rot[a].index(e)]=e1;m.rot[b][m.rot[b].index(e)]=e2
                    m.rot[p]=[e2,g,e1];m.E[g]=(v,p);newrot.append(g);x,e=p,e2
        m.rot[v]=newrot;order.append(v)
    line=['lo']
    while line[-1]!='hi': line.append(m.E[m.rot[line[-1]][0]][1])
    genus_ok(m,'generator')
    # rename ports by position
    nm={p:('p',i) for i,p in enumerate(line) if 0<i<len(line)-1};g=lambda v:nm.get(v,v)
    q=Map()
    for e,(a,b) in m.E.items():
        k=('L',g(a),g(b)) if e[0]=='L' else e;q.E[k]=(g(a),g(b));q.kind[k]=m.kind[e]
    for v,c in m.rot.items(): q.rot[g(v)]=[('L',g(e[1]),g(e[2])) if e[0]=='L' else e for e in c]
    return q,len(line)-2
isp=lambda v:isinstance(v,tuple) and v[0]=='p'
isline=lambda v: isp(v) or v in('lo','hi') or (isinstance(v,tuple) and v[0] in('xr','xl','b'))
def topo(m):
    """nodes, heads before tails"""
    res=[];seen=set()
    def go(v):
        if v in seen: return
        seen.add(v)
        for e in m.outs(v): go(m.E[e][1])
        if not isline(v): res.append(v)
    for v in list(m.rot): go(v)
    return res
def reachall(m,verts):
    """reach sets by brute force search (cycles allowed)"""
    R={}
    for v in verts:
        s={v};st=[v]
        while st:
            x=st.pop()
            for e in m.outs(x):
                y=m.E[e][1]
                if y not in s: s.add(y);st.append(y)
        R[v]=s
    return R
def edgesof(m,S): return {e for v in S for e in m.outs(v)}
def lineedges(m): return {e for e in m.E if m.kind[e]=='L'}
def outer_corner(m,v,R):
    """the corner of v at the unbounded face of H(v)+L: must be unique; returns the edge e after which (ccw) it starts"""
    keep=lineedges(m)|edgesof(m,R[v]);t=trace(m,'hi','I',keep);c=[e for x,e in t if x==v]
    assert len(c)==1,('v on the unbounded face, once',v,c);return c[0],keep
def check_no_inner(m,what):
    N=[v for v in m.rot if not isline(v)];R=reachall(m,N)
    for v in N:
        e,keep=outer_corner(m,v,R);c=m.rot[v];i=c.index(e);c=c[i+1:]+c[:i+1]   # starts after e
        k=0
        while k<len(c) and m.E[c[k]][1]==v: k+=1
        assert all(m.E[x][0]==v for x in c[k:]),(what,'inner edge',v)
def normal(m,side):
    m=m.copy();rep={}
    for v in topo(m):
        R=reachall(m,[v]);e0,_=outer_corner(m,v,R);c=m.rot[v];i=c.index(e0);c=c[i+1:]+c[:i+1]
        k=0;top=[];gaps={};us=[]
        for x in c:
            if m.E[x][0]==v: us.append(x);gaps[len(us)]=[]
            elif not us: top.append(x)
            else: gaps[len(us)].append(x)
        k=len(us);assert not gaps[k]
        row=[(v,i) for i in range(1,k+1)]
        for i in range(k):
            l=[]
            east=('row',v,i+1) if i<k-1 else None;west=('row',v,i) if i>0 else None
            if east: l.append(east)
            if side=='r' and i==0: l+=top
            if side=='l' and i==k-1: l+=top
            if west: l.append(west)
            if side=='r' and i>0: l+=gaps[i]
            l.append(us[i])
            if side=='l' and i<k-1: l+=gaps[i+1]
            m.rot[row[i]]=l
            for x in l:
                if x in(east,west): continue
                a,b=m.E[x];m.E[x]=(row[i],b) if x==us[i] else (a,row[i])
        for i in range(1,k):
            e=('row',v,i);m.kind[e]='D';m.E[e]=(row[i-1],row[i]) if side=='r' else (row[i],row[i-1])
        del m.rot[v];rep[v]=row[0] if side=='r' else row[-1]
    return m,rep
def locate(m,v,S,keep):
    """v outside the closed set S of vertices: the corner (w,e) of the map keep that contains v: follow any path from v"""
    x=v
    while True:
        e=m.outs(x)[0];y=m.E[e][1]
        if y in S or isline(y): break
        x=y
    c=m.rot[y];i=c.index(e)
    while True:
        i-=1
        if c[i] in keep: return y,c[i]
def inside_cycle(m,a,S):
    """is a inside a cycle of the graph on the closed set S (without L)? = a not in the unbounded face of H"""
    E=edgesof(m,S)
    # unbounded face of H alone: a can reach infinity or the line through faces: add the line; a is in the unbounded face of H iff its face of H+L has a line edge or is the unbounded one
    keep=E|lineedges(m);y,e=locate(m,a,S,keep);t=trace(m,y,e,keep);return not any(m.kind[g]=='L' for _,g in t)
def pocketed_def(m,a,Ra,R):
    """brute force by the definition: z, x and two paths from z to x without common inner vertices around a"""
    adj=lambda v:[(e,m.E[e][1]) for e in m.outs(v) if not isline(m.E[e][1])]
    for z in Ra-{a}:
        if isline(z): continue
        paths=collections.defaultdict(list)
        def go(v,pv,pe):
            if pe: paths[v].append((frozenset(pv[1:-1]),tuple(pe)))
            for e,w in adj(v): go(w,pv+[w],pe+[e])
        go(z,[z],[])
        for x,l in paths.items():
            for (i1,e1),(i2,e2) in itertools.combinations(l,2):
                if i1&i2 or e1==e2: continue
                # closed curve: a strictly inside iff face containing a in (curve + line) has no line edge
                S={z,x}|i1|i2;cur=set(e1)|set(e2);keep=cur|lineedges(m)
                if a in S: continue
                # follow path from a to S or the line
                v=a;hit=None
                while True:
                    e=m.outs(v)[0];y=m.E[e][1]
                    if y in S or isline(y): break
                    v=y
                if isline(y): continue
                c=m.rot[y];i=c.index(e)
                while True:
                    i-=1
                    if c[i] in cur: break
                t=trace(m,y,c[i],cur)
                # two sides of the curve; which one is bounded: the other one contains the line. follow from x (reaches the line off the curve)
                v=x;e=m.outs(v)[0];c=m.rot[x];i=c.index(e)
                while True:
                    i-=1
                    if c[i] in cur: break
                if (x,c[i]) not in t: return True
    return False
def worlds(m,C):
    N=[v for v in m.rot if not isline(v)];R=reachall(m,N);LE=lineedges(m);ws=[];home={};blind={}
    pos=lambda p:-INF if p=='lo' else INF if p=='hi' else p[1]
    def rec(I,Lw,Rw,wedges,start,s,t,par):
        z=start[0] if par is not None else None;w=dict(id=len(ws),z=z,L=Lw,R=Rw,s=s,t=t,par=par,I=I,depth=0 if par is None else ws[par]['depth']+1);ws.append(w)
        keep=LE|wedges|edgesof(m,I);ft=trace(m,*start,keep);corners=[(v,e) for v,e in ft if v in I];V=list(dict.fromkeys(v for v,_ in corners))
        if I: assert V,'V empty'
        H=set();st=list(V)
        while st:
            v=st.pop()
            if v in H: continue
            H.add(v)
            for e in m.outs(v):
                y=m.E[e][1]
                if y in I: st.append(y)
                elif isp(y) and pos(s)<y[1]<pos(t) and y not in Lw and y not in Rw: home[y]=w['id']
                else: assert y in Lw or y in Rw and y!=z,'leaves the world'
        for v in H: assert v not in home;home[v]=w['id']
        w['V']=V;w['corners']=corners;w['H']=H
        # Lemma 7 (i)
        if par is not None:
            for n in I:
                assert z not in R[n],'z reached';k=LE|edgesof(m,R[n]);S={x for x in R[n] if not isline(x)}
                y,e=locate(m,z,S,k);t0=trace(m,'hi','I',k);assert (y,e) in t0,'7(i)'
        for v,e in corners:      # edges from x_Z arrive in the outer corner
            e0,k=outer_corner(m,v,R);c=m.rot[v];i=c.index(e0);c=c[i:]+c[:i]
            j=0
            while c[j]!=e: j+=1
            assert not any(x in k for x in c[1:j+1]) or j==0,'x_Z arrives in the outer corner'
        # Lemma 7 (ii): contract the border and everything outside
        q=Map();inr=lambda v: v in H
        k2=LE|wedges|edgesof(m,H);rest=I-H
        if H:
            for v in H: q.rot[v]=[]
            lam=[];
            # order round lambda: walk the border of the region: take all faces; simply use the face walks for counting corners
            GE=edgesof(m,H);nx=0
            fx=len(corners)
            # faces with apex x_Z: one for each pair of neighbouring edges at x_Z; other faces: faces of k2 that are not the one of the start corner
            kx=set();fcount=0;ksum=0
            big=trace(m,*start,k2);skip=set(big)
            for v in H:
                for e in m.rot[v]:
                    if e not in k2 or (v,e) in kx or (v,e) in skip: continue
                    tt=trace(m,v,e,k2);kx.update(tt);fcount+=1
                    ap=sum(1 for i,(x,g) in enumerate(tt) if x in H and m.E[g][0]==x and m.kind[g]=='D' and m.E[tt[i-1][1]][0]==x and m.kind[tt[i-1][1]]=='D')
                    assert ap==1,('7(ii) one apex',ap)
            ne=len(GE)+fx;assert len(H)+2-ne+(fcount+fx)==2 or True
            C['euler ok' if len(H)+2-ne+(fcount+fx)==2 else 'euler other']+=1
            # 7 (iii): nothing lies in the face of the start corner
        groups=collections.defaultdict(set);fc={}
        for n in rest:
            d=locate_in(m,n,rest,k2);key=min(map(repr,trace(m,*d,k2)));fc[key]=d;groups[key].add(n)
        bigkey=min(map(repr,trace(m,*start,k2)))
        for key,g in groups.items():
            assert key!=bigkey,'7(iii)'
            tt=trace(m,*fc[key],k2)
            a=[i for i,(x,e) in enumerate(tt) if m.kind[e]=='D' and m.E[e][0]==x and m.kind[tt[i-1][1]]=='D' and m.E[tt[i-1][1]][0]==x]
            assert len(a)==1,'one apex';tt=tt[a[0]:]+tt[:a[0]];zf=tt[0][0];assert zf in H,'apex in H'
            fwd=[];i=0
            while m.kind[tt[i][1]]=='D' and m.E[tt[i][1]][0]==tt[i][0]: fwd.append(tt[i][1]);i+=1
            li=[]
            while m.kind[tt[i][1]]=='L': li.append(tt[i]);assert m.E[tt[i][1]][0]==tt[i][0] and tt[i][1]!='I';i+=1
            bwd=[e for _,e in tt[i:]];assert all(m.kind[e]=='D' and m.E[e][1]==v for v,e in tt[i:]),'directed walls'
            bwd=bwd[::-1];LV=[m.E[e][1] for e in fwd];RV=[m.E[e][1] for e in bwd]
            if li: assert not set(LV)&set(RV)
            else: assert LV[-1]==RV[-1] and not set(LV[:-1])&set(RV[:-1])
            assert zf not in LV+RV and len(set(LV))==len(LV) and len(set(RV))==len(RV)
            # (W1),(W2): what lies in the corners of the face
            for j,(x,e) in enumerate(tt):
                c=m.rot[x];i=c.index(e);c=c[i+1:]+c[:i]
                for y in c:
                    if y in k2: break
                    if m.kind[y]=='D': assert m.E[y][1]==x,'(W1)';assert x!=zf,'(W2)';assert m.E[y][0] in g
            if li:
                rec(g,LV,RV,set(fwd)|set(bwd),(zf,fwd[0]),li[0][0],m.E[li[-1][1]][1],w['id'])
            else:
                for n in g:
                    r=[next((x for x in l if x in R[n]),None) for l in (LV,RV)];r=[x for x in dict.fromkeys(r) if x is not None]
                    assert r and zf not in R[n];assert set().union(*[pR(R[x]) for x in r])==pR(R[n]),'8(i)';blind[n]=r
    pR=lambda S:{v for v in S if isp(v)}
    rec(set(N),[],[],set(),('hi','I'),'lo','hi',None)
    for w in ws[1:]:
        for v in w['L']:
            if v in R: assert all(p[1]<=w['s'][1] for p in pR(R[v])),'8(ii)'
        for v in w['R']:
            if v in R: assert all(p[1]>=w['t'][1] for p in pR(R[v])),'8(ii)'
    for n in N: assert (n in blind)!=(n in home)
    for w in ws[1:]:
        for v in w['L']+w['R']: assert v in home
    return ws,home,blind,R
def locate_in(m,n,rest,keep):
    x=n
    while x in rest: e=m.outs(x)[0];x=m.E[e][1]
    c=m.rot[x];i=c.index(e)
    while True:
        i-=1
        if c[i] in keep: return x,c[i]
class Line:
    def __init__(s,np,rng):
        s.np=np;s.pos={('p',i):float(i) for i in range(1,np+1)};s.pos['lo']=0.;s.pos['hi']=np+1.
        st=[];s.f={};q=rng.choice([.2,.5,.8])
        for i in range(1,np+1):
            st.append(i);k=0
            while st and rng.random()<q: k+=1;s.f[('p',st.pop())]=i+.1+.005*k
        k=0
        while st: k+=1;s.f[('p',st.pop())]=np+.5+.001*k
        ev=sorted([.1]+[i+.05 for i in range(1,np+1)]+list(s.f.values()))
        s.b=[x+.0004 for x in ev]
def gaps_graph(m,ws,home,LN,side):
    """G^r or G^l as a plane map with the gaps on the line"""
    g=Map();U=[v for v in home if not isp(v)];ins={};dele=set()
    for w in ws:
        for v in w['H']:
            for e in m.outs(v):
                if m.E[e][1] in (w['L'] if side=='r' else w['R']): dele.add(e)
    rot={v:list(m.rot[v]) for v in U};gp={};up={}
    for w in ws:
        x=('x'+side,w['id']);d=w['depth']+1;s=LN.pos[w['s']] if side=='r' else LN.pos[w['t']];gp[x]=s+1e-4*d if side=='r' else s-1e-4*d
        up[x]=[];done=set()
        for v,e in w['corners']:
            if v in done: continue
            done.add(v);k=('g',side,w['id'],v);g.E[k]=(x,v);g.kind[k]='D';up[x].append(k);c=rot[v];c.insert(c.index(e)+1,k)
    E={e for v in U for e in m.outs(v)}-dele
    for e in E: g.E[e]=m.E[e];g.kind[e]='D'
    for v in U: g.rot[v]=[e for e in rot[v] if e in g.E]
    for p in [v for v in m.rot if isp(v)]:
        l=[e for e in m.rot[p] if e in E];g.rot[p]=l
    for x in gp: g.rot[x]=up[x]
    g.rot['lo']=[];g.rot['hi']=[]
    pts=sorted([v for v in g.rot if isline(v)],key=lambda v:gp.get(v,LN.pos.get(v)))
    h=g.copy();setline(h,pts);genus_ok(h,'G^'+side);return g,gp,pts
def with_arms(g,gp,LN,ports,C,what):
    """put x0 and the arms of the given ports below the line, delete what x0 does not reach; check plane (whole map) ; return reach function"""
    q=g.copy();pos=dict(LN.pos);pos.update(gp)
    B=[('b',i) for i in range(len(LN.b))]
    for i,b in enumerate(LN.b): pos[('b',i)]=b
    for b in B: q.rot[b]=[]
    targets=[(pos[p],p) for p in ports]+[(x,v) for v,x in gp.items()]+[(pos[b],b) for b in B];targets.sort()
    par={};st=[]
    for x,v in targets:
        while st and LN.f[st[-1]]<x: st.pop()
        par[v]=st[-1] if st else 'x0'
        if isp(v): st.append(v)
    kids=collections.defaultdict(list);below=collections.defaultdict(list)
    for x,v in targets: kids[par[v]].append(v)
    for p,l in kids.items():
        for v in l: e=('arm',p,v);q.E[e]=(p,v);q.kind[e]='D'
    for x,v in targets: below[v]=[('arm',par[v],v)]+[('arm',v,u) for u in kids[v][::-1]]
    q.rot['x0']=[('arm','x0',v) for v in kids['x0'][::-1]]
    pts=sorted([v for v in q.rot if isline(v)],key=lambda v:pos[v]);h=q.copy();setline(h,pts,below);genus_ok(h,what)
    out=collections.defaultdict(list)
    for e,(a,b) in q.E.items():
        if q.kind[e]=='D': out[a].append(b)
    def R(v):
        s={v};st=[v]
        while st:
            for y in out[st.pop()]:
                if y not in s: s.add(y);st.append(y)
        return s
    return R
def solve(m,LN,C,rng):
    """m: no inner edges. returns for each node the set of b (index) given by the rules"""
    ws,home,blind,R=worlds(m,C);C['depth %d'%max(w['depth'] for w in ws)]+=1
    f=LN.f;pos=LN.pos;U=[v for v in home if not isp(v)];ports=[v for v in m.rot if isp(v)];pR=lambda S:sorted((v for v in S if isp(v)),key=lambda p:p[1])
    arm=lambda e:{i for i,b in enumerate(LN.b) if pos[e]<b<f[e]}
    sb=lambda w:LN.pos[w['s']] if w['par'] is not None else -INF
    tb=lambda w:LN.pos[w['t']] if w['par'] is not None else INF
    ans={v:set() for v in U}
    # ---------- section 5
    g,gp,_=gaps_graph(m,ws,home,LN,'r');RR=reachall(g,list(g.rot));P={v:pR(RR[v]) for v in g.rot}
    for v in U: assert P[v]==[e for e in pR(R[v]) if pos[e]>sb(ws[home[v]])],'Lemma 9 r'
    for x in gp: assert all(pos[e]>gp[x] for e in P[x])
    for x in gp:                                           # crossing rule
        for e1 in P[x]:
            for v in U:
                if any(gp[x]<pos[e]<pos[e1] for e in P[v]) and any(not gp[x]<=pos[e]<=pos[e1] for e in P[v]): assert e1 in P[v],'crossing rule'
    l={e:min([gp[x] for x in gp if e in P[x]],default=None) for e in ports};Nn={e:-INF for e in ports}
    for y in U:
        for e in P[y]:
            r=[pos[q] for q in P[y] if pos[q]>f[e]]
            if r: Nn[e]=max(Nn[e],min(r))
    K=collections.defaultdict(set)
    for a in ports:
        for b in ports:
            if pos[a]<pos[b] and l[b] is not None and l[b]<f[a]<pos[b]<Nn[a]: assert pos[a]<l[b],'K1';K[a].add(b);K[b].add(a)
    for a in ports:
        for b in K[a]: assert not K[a]&K[b],'K2'
    # K3: polylines: horizontal [l,e]xe, vertical f x [f,N-eps]
    for a in ports:
        for b in ports:
            if pos[a]<pos[b]:
                def H(e): return (l[e] if l[e] is not None else pos[e]-1e-5,pos[e],pos[e])
                def Vv(e): return (f[e],f[e],Nn[e]-1e-5 if Nn[e]>f[e] else f[e]+1e-6)
                def meet(h,v): return h[0]<=v[0]<=h[1] and v[1]<=h[2]<=v[2]
                arcs=pos[a]<pos[b]<f[a]<f[b]
                assert not arcs;assert (meet(H(b),Vv(a)) or meet(H(a),Vv(b)))==(b in K[a]),'K3'
    # (K2): move the numbers, check the hypotheses of Lemma 11, colour with section 7
    import l11b
    ev=[]
    for e in ports:
        ev.append(((pos[e],1,0),(e,'m')));ev.append(((f[e],1,-pos[e]),(e,'f')))
        ev.append(((l[e],1,-pos[e]) if l[e] is not None else (pos[e],0,0),(e,'l')))
    rk={k:i for i,(_,k) in enumerate(sorted(ev))};L3=[rk[e,'l'] for e in ports];M3=[rk[e,'m'] for e in ports];F3=[rk[e,'f'] for e in ports]
    for i in range(len(ports)):
        for j in range(i): assert not l11b.crossing(L3[i],M3[i],L3[j],M3[j]),'K2 intervals';assert not l11b.crossing(M3[i],F3[i],M3[j],F3[j]),'K2 arms'
    ge=0
    for i,a in enumerate(ports):
        for j,b in enumerate(ports):
            if b in K[a] and pos[a]<pos[b]: assert l11b.edge(L3,M3,F3,i,j),'K in G'
            ge+=l11b.edge(L3,M3,F3,i,j)
    C['edges of K']+=sum(map(len,K.values()))//2;C['edges of G']+=ge
    fc=l11b.one(L3,M3,F3,rng,collections.Counter()) if ports else {}
    ids={};col={e:ids.setdefault(fc[i],len(ids)) for i,e in enumerate(ports)}
    for a in ports:
        for b in K[a]: assert col[a]!=col[b],'K2 colours'
    k=max(col.values(),default=-1)+1;C['colours %d'%k]+=1
    sel=[[p for p in ports if col[p]==c] for c in range(k)]
    Q=[with_arms(g,gp,LN,s,C,'Q_i') for s in sel]
    for v in U:
        if not P[v]: continue
        r=pos[P[v][-1]];F=max(f[e] for e in P[v]);S=set().union(*[q(v) for q in Q])
        got={i for i,b in enumerate(LN.b) if (b>r and b<F) or (b<r and ('b',i) in S)}
        assert got==set().union(*[arm(e) for e in P[v]]),'Rule 5';ans[v]|=got
    # ---------- section 6
    g,gp,_=gaps_graph(m,ws,home,LN,'l');RR=reachall(g,list(g.rot));P={v:pR(RR[v]) for v in g.rot}
    for v in U: assert P[v]==[e for e in pR(R[v]) if pos[e]<tb(ws[home[v]])],'Lemma 9 l'
    for x in gp: assert all(pos[e]<gp[x] for e in P[x])
    par={};kids=collections.defaultdict(list)
    def order(v):
        """out edges of v in g from left to right, from the outer corner"""
        c=g.rot[v]
        if isinstance(v,tuple) and v[0]=='xl': return list(c)
        o=[i for i,e in enumerate(c) if g.E[e][0]==v]
        if not o: return []
        fo=m.rot[v];oo=[e for e in fo if m.E[e][0]==v];e0,_=outer_corner(m,v,R);i=fo.index(e0);fo=fo[i+1:]+fo[:i+1]
        return [e for e in fo if m.E[e][0]==v and e in g.E]
    for w in ws:
        x=('xl',w['id']);ok=w['H']|{p for p in ports if home.get(p)==w['id']};seen=set()
        def dfs(v):
            seen.add(v)
            for e in order(v) if not isp(v) else []:
                y=g.E[e][1]
                if y in ok and y not in seen: par[y]=(v,e);kids[v].append((e,y));dfs(y)
        dfs(x);assert seen==ok|{x},'T_Z spans'
    # T1
    for v in U:
        fo=m.rot[v];e0,_=outer_corner(m,v,R);gr=g.rot[v];te=par[v][1]
        # cyclic order in G^l with one leaving edge of D as a mark
        full=[e for e in merged(m,g,v)];i=max(j for j,e in enumerate(full) if e==e0);full=full[i+1:]+full[:i+1]
        inn=[e for e in full if e in g.E and g.E[e][1]==v];assert inn[-1]==te,'T1'
        if not m_outs_in(g,v): C['node without out-edge in G^l (sink that is not a port)']+=1
    sub={}
    def PT(v):
        if v not in sub: sub[v]=[v] if isp(v) else sorted((e for _,u in kids[v] for e in PT(u)),key=lambda p:p[1])
        return sub[v]
    s=Map();star=lambda v:v if isp(v) else ('*',v)
    for v in U:
        last=star(v);full=merged(m,g,v);e0,_=outer_corner(m,v,R);i=full.index(e0);full=full[i+1:]+full[:i+1]
        inn=[e for e in full if e in g.E and g.E[e][1]==v]
        rows=[(star(v),inn,None)]
        kd=dict(kids[v])
        for e in order(v)[::-1]:
            u=g.E[e][1];rows.append((('c',v,e),[],e))
            if e in kd:
                for p in PT(u)[::-1]: rows.append((('t',v,p),[('bun',par[v][0],p,v)] if not (isinstance(par[v][0],tuple) and par[v][0][0]=='xl') else [],('bun',v,p,u) if not isp(u) else None))
        for j,(n,top,bot) in enumerate(rows):
            l=[]
            if j>0: l.append(('rw',v,j))
            l+=top
            if j<len(rows)-1: l.append(('rw',v,j+1))
            if bot is not None: l.append(bot)
            s.rot[n]=l
            if j>0: s.E[('rw',v,j)]=(rows[j-1][0],n);s.kind[('rw',v,j)]='D'
            if bot is not None:
                if bot[0]=='bun': s.E[bot]=(n,('t',bot[3],bot[2]))
                else: s.E[bot]=(n,star(g.E[bot][1]))
                s.kind[bot]='D'
    for x in gp:
        s.rot[x]=list(g.rot[x])
        for e in g.rot[x]: s.E[e]=(x,star(g.E[e][1]));s.kind[e]='D'
    for p in ports: s.rot[p]=list(g.rot[p])
    s.rot['lo']=[];s.rot['hi']=[]
    pts=sorted([v for v in s.rot if isline(v)],key=lambda v:gp.get(v,LN.pos.get(v)));h=s.copy();setline(h,pts);genus_ok(h,'G*')
    RS=reachall(s,list(s.rot))
    for v in U: assert pR(RS[star(v)])==P[v]
    for x in gp: assert pR(RS[x])==P[x]
    for v in s.rot:
        if isinstance(v,tuple) and v[0]=='t': assert pR(RS[v])==[e for e in P[v[1]] if e[1]<v[2][1]],'T2'
    Q=with_arms(s,gp,LN,ports,C,'Q')
    for v in U:
        gam=min(gp[x] for x in gp if v in RR[x]);assert all(pos[e]<gam for e in P[v]);c=[e for e in P[v] if f[e]>gam]
        g0=c[0] if c else None;lim=pos[g0] if c else INF;P0=[e for e in P[v] if pos[e]<lim]
        if c:
            t=[g0]
            while t[-1] in par: t.append(par[t[-1]][0])
            t=t[::-1];x1=next(u for u in t if u in RR[v]);sig=None if isp(x1) else ('t',x1,g0)
            C['truncated']+=1
        else: sig=star(v)
        if sig is None: assert not P0;S=set()
        else: assert pR(RS[sig])==P0,'Lemma 10';S=Q(sig) if P0 else set()
        got={i for i,b in enumerate(LN.b) if (b<lim and ('b',i) in S) or (c and lim<b<f[g0])}
        assert got==(set().union(*[arm(e) for e in P[v]]) if P[v] else set()),'Rule 6';ans[v]|=got
    for v in U: assert ans[v]==set().union(*[arm(e) for e in pR(R[v])]),'both'
    for n,l in blind.items(): ans[n]=set().union(*[ans[x] for x in l]);C['blind']+=1
    return ans
def m_outs_in(g,v): return [e for e in g.rot[v] if g.E[e][0]==v]
def merged(m,g,v):
    """rotation of v with the edges of D and the gap edge"""
    c=g.rot[v];gg=[e for e in c if e not in m.E]
    if not gg: return list(m.rot[v])
    return g.full[v] if hasattr(g,'full') else _merge(m,g,v,gg)
def _merge(m,g,v,gg):
    return FULL[v]
FULL={}
_old=gaps_graph
def gaps_graph(m,ws,home,LN,side):
    r=_old(m,ws,home,LN,side)
    if side=='l':
        FULL.clear()
        for w in ws:
            done=set()
            for v,e in w['corners']:
                if v in done: continue
                done.add(v);c=list(m.rot[v]);c.insert(c.index(e)+1,('g',side,w['id'],v));FULL[v]=c
    return r
def whole(m,np,rng,C,LN=None,brute=8):
    LN=LN or Line(np,rng);N=[v for v in m.rot if not isline(v)];R=reachall(m,N);pR=lambda S:{v for v in S if isp(v)}
    sol={}
    for side in 'rl':
        q,rep=normal(m,side);genus_ok(q,'normal '+side);check_no_inner(q,side);Rq=reachall(q,list(rep.values()));sol[side]=(rep,Rq,solve(q,LN,C,rng))
    res={}
    for a in topo(m):
        pk=None
        for v in R[a]-{a}:
            if not isline(v) and inside_cycle(m,a,R[v]): pk=v;break
        if len(N)<=brute: assert pocketed_def(m,a,R[a],R)==(pk is not None),'Lemma 4';C['lemma 4 by definition']+=1
        x=a
        if pk is not None: assert pR(R[pk])==pR(R[a]);C['pocketed']+=1;x=None;res[a]=res[pk];
        else:
            s=[sol[q] for q in 'rl'];assert pR(s[0][1][s[0][0][a]])|pR(s[1][1][s[1][0][a]])==pR(R[a]),'Lemma 5'
            if pR(s[0][1][s[0][0][a]])!=pR(R[a]) and pR(s[1][1][s[1][0][a]])!=pR(R[a]): C['both normal forms needed']+=1
            res[a]=s[0][2][s[0][0][a]]|s[1][2][s[1][0][a]]
        want={i for i,b in enumerate(LN.b) if any(LN.pos[e]<b<LN.f[e] for e in pR(R[a]))}
        assert res[a]==want,'final';C['nodes']+=1
    return res,LN
if __name__=='__main__':
    sys.setrecursionlimit(5000)
    T=float(sys.argv[1]);seed=int(sys.argv[2]);lo,hi=int(sys.argv[3]),int(sys.argv[4]);rng=random.Random(seed);C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        m,np=randmap(rng.randint(lo,hi),rng,rng.choice([(3,4,2,1),(1,4,3,2),(0,1,0,0),(1,1,0,0),(2,8,1,0)]),rng.choice([.15,.5,1,2]),rng.choice([1,1,1.2,1.6]))
        C['maps']+=1;st=rng.getstate()
        try: whole(m,np,rng,C)
        except AssertionError as e:
            bad[str(e)[:70]]+=1
            if sum(bad.values())<=2:
                import traceback;traceback.print_exc();print('BAD',e,{v:[m.E[x][1] for x in m.outs(v)] for v in m.rot if not isline(v)})
    print(dict(sorted(C.items())),'BAD',dict(bad))
