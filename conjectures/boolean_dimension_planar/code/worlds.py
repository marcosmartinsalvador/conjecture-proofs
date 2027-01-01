"""World decomposition of a random tree-form map, colours of pairs, and the flips that the colours do not separate.
Face lists are counterclockwise (interior on the left)."""
import random,sys,itertools,collections
def rand_inst(m,n,rng,dang=.25,wide=.33):
    c=[0]+[rng.choice([0,0,1,1,2]) for _ in range(m)]
    f=[m]*(m+1); st=[]; clos=[[] for _ in range(m+1)]
    for x in range(1,m+1):
        st.append(x)
        for _ in range(c[x]):
            if st: e=st.pop(); f[e]=x; clos[x].append(e)
    clos[m]+=st[::-1]
    G=dict(m=m,f=f,clos=clos,out={x:[] for x in range(1,m+1)},edges=[])   # edges: (tail,head)
    F=[(list(range(1,m+1)),[('L',x) for x in range(1,m)]+[('I',0)])]
    for _ in range(n):
        w=[len(b) for b,d in F]; i=rng.choices(range(len(F)),w)[0]; b,d=F[i]; s=len(b)
        k=1 if rng.random()<dang else min(s,rng.choice([2,2,3,4])); p=sorted(rng.sample(range(s),k))
        if rng.random()<wide and s>1: p=sorted(set(p)|{0,s-1})
        v=m+1+len(G['out'])-m; G['out'][v]=[b[q] for q in p]; ne=[]
        for q in p: G['edges'].append((v,b[q])); ne.append(('E',len(G['edges'])-1))
        outer=(b[:p[0]+1]+[v]+b[p[-1]:], d[:p[0]]+[ne[0],ne[-1]]+d[p[-1]:])
        for j in range(len(p)-1): F.append((b[p[j]:p[j+1]+1]+[v], d[p[j]:p[j+1]]+[ne[j+1],ne[j]]))
        F[i]=outer
    G['F']=F; G['N']=len(G['out']); return G
def analyse(G):
    m=G['m']; N=G['N']; out=G['out']; E=G['edges']; F=G['F']
    R={}; D={}
    for v in range(1,N+1):
        R[v]=(1<<v) if v<=m else 0; D[v]={v}
        for u in out[v]: R[v]|=R[u]; D[v]|=D[u]
    sides=collections.defaultdict(list)
    for i,(b,d) in enumerate(F):
        for j,x in enumerate(d): sides[x].append((i,j))
    segface={x[1]:sides[x][0][0] for x in sides if x[0]=='L'}; top=sides[('I',0)][0][0]
    worlds=[]; W={}   # world of each vertex
    def verts(faces): return {v for i in faces for v in F[i][0]}
    def make(faces,boundary,phi,parent,apex,lp,rp):
        idx=len(worlds); w=dict(id=idx,faces=faces,parent=parent,apex=apex,lp=lp,rp=rp,kids=[],depth=0 if parent is None else worlds[parent]['depth']+1); worlds.append(w)
        if parent is not None: worlds[parent]['kids'].append(idx)
        vis=[v for v in F[phi][0] if v not in boundary]
        H=set()
        for v in vis: H|=D[v]
        H={v for v in H if v not in W}; w['H']=H; w['vis']=[v for v in vis if v in H]
        for v in H: W[v]=idx
        cl=H|boundary
        inH=lambda e: E[e][0] in cl and E[e][1] in cl and (E[e][0] in H or E[e] in w0 )
        # components of faces across edges whose tail is not in H and which are not boundary edges
        seen=set()
        for s in faces:
            if s in seen: continue
            comp={s}; stack=[s]; seen.add(s)
            while stack:
                i=stack.pop()
                for x in F[i][1]:
                    if x[0]!='E': continue
                    t=E[x[1]][0]
                    if t in H or t in boundary: continue
                    for (k,_) in sides[x]:
                        if k not in comp: assert k in faces; comp.add(k); stack.append(k); seen.add(k)
            inner={v for v in verts(comp)}-cl-set(W)
            if phi in comp:
                assert not [v for v in inner if v>m],('inner vertices seen from the top',inner); continue
            if not inner: continue
            # boundary of comp
            fw={}; bw={}
            for i in comp:
                b,d=F[i]
                for j,x in enumerate(d):
                    if x[0]!='E': continue
                    t,h=E[x[1]]
                    if not (t in H or t in boundary): continue
                    if b[j]==t and b[(j+1)%len(b)]==h: fw[t]=(h,i)
                    else: bw[t]=(h,i)
            heads={h for h,_ in fw.values()}; z=[t for t in fw if t not in heads]
            assert len(z)==1,('apex',z,fw,bw); z=z[0]; assert z in bw
            L=[z]
            while L[-1] in fw: L.append(fw[L[-1]][0])
            Rr=[z]
            while Rr[-1] in bw: Rr.append(bw[Rr[-1]][0])
            make(comp,set(L)|set(Rr),fw[z][1],idx,z,L,Rr)
    w0=set()
    make(set(range(len(F))),set(),top,None,None,[],[])
    G.update(R=R,D=D,W=W,worlds=worlds)
    # b positions: (gap g, ancestors mask)
    B=[]; f=G['f']
    for g in range(1,m+1):
        anc=0
        for e in range(1,g+1):
            if f[e]>=g: anc|=1<<e
        B.append((g,anc)); cur=anc
        for e in G['clos'][g]:
            an2=0
            for x in range(1,e+1):
                if f[x]>=f[e] : an2|=1<<x
            if an2!=B[-1][1]: B.append((g,an2))
    G['B']=B
    fw={}                       # deepest world of each segment
    for w in worlds:
        for i in w['faces']: fw[i]=w['id'] if i not in fw or worlds[fw[i]]['depth']<w['depth'] else fw[i]
    G['Wb']=[fw[segface[g]] if g<m else 0 for g,_ in B]
    return G
def chain(G,w):
    c=[]
    while w is not None: c.append(w); w=G['worlds'][w]['parent']
    return c
if __name__=='__main__':
    T=int(sys.argv[1]); rng=random.Random(int(sys.argv[2])); C=collections.Counter(); bad=0
    for it in range(T):
        G=rand_inst(rng.randint(4,14),rng.randint(4,24),rng)
        try: analyse(G); C[max(w['depth'] for w in G['worlds'])]+=1
        except AssertionError as e:
            bad+=1
            if bad<4: print('FAIL',e,G['out'],G['F'][:3])
    print('depths',dict(C),'bad',bad)
