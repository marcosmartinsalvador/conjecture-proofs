"""Parts used by full3.py: normal form without inner edges, worlds, coverage of the reached ports by the right graph and the left graph.
usage: v3.py seconds seed "(mlo,mhi)" "(nlo,nhi)" dang wide"""
import random,sys,time,collections
from worlds import rand_inst
class M:
    """plane map: rot[v] = counterclockwise list of edge ids; E[e]=(tail,head) for arrows, line pieces ('L',x) join ports x,x+1, ('I',0) joins port m to port 1 above"""
    def __init__(s,m): s.m=m;s.rot={};s.E={}
    def ends(s,e): return s.E[e]
    def other(s,e,v): a,b=s.E[e]; return b if a==v else a
def from_inst(G):
    m=G['m'];P=M(m)
    for x in range(1,m): P.E[('L',x)]=(x,x+1)
    P.E[('I',0)]=(m,1)
    for i,(t,h) in enumerate(G['edges']): P.E[('E',i)]=(t,h)
    nxt=collections.defaultdict(dict)
    for b,d in G['F']:
        for j in range(len(b)): nxt[b[j]][d[j]]=d[j-1]
    for v,N in nxt.items():
        s=([x for x in N if x not in N.values()] or [next(iter(N))])[0];c=[s]
        while c[-1] in N and N[c[-1]]!=s: c.append(N[c[-1]])
        N=set(N)|set(N.values())
        assert len(c)==len(N);P.rot[v]=c
    P.order=list(range(1,G['N']+1));return P
def mirror(P):
    m=P.m;Q=M(m);g=lambda v: m+1-v if isinstance(v,int) and v<=m else v
    h=lambda e: ('L',m-e[1]) if e[0]=='L' else e
    for e,(a,b) in P.E.items():
        Q.E[h(e)]=(m-e[1],m-e[1]+1) if e[0]=='L' else (m,1) if e[0]=='I' else (g(a),g(b))
    for v,c in P.rot.items(): Q.rot[g(v)]=[h(e) for e in c[::-1]]
    Q.order=[g(v) for v in P.order];return Q
isE=lambda e: e[0]=='E' or e[0]=='R'
def trace(P,dart,keep):
    """face on the left of the dart (v,e) leaving v; only edges in keep"""
    res=[];v,e=dart
    while True:
        res.append((v,e));w=P.other(e,v);c=P.rot[w];i=c.index(e)
        while True:
            i-=1
            if c[i] in keep: break
        v,e=w,c[i]
        if (v,e)==dart: return res
def normal(P):
    """right normal form: nodes (v,i); full node of v is (v,1); ports stay"""
    m=P.m;Q=M(m);Q.full={}
    line=[e for e in P.E if not isE(e)]
    rot={v:list(c) for v,c in P.rot.items()};E=dict(P.E);P2=M(m);P2.rot=rot;P2.E=E;reachE={x:set() for x in range(1,m+1)};order=list(range(1,m+1));Q.full={x:x for x in range(1,m+1)};new=0
    for v in P.order:
        if isinstance(v,int) and v<=m: continue
        c=rot[v];outs=[e for e in c if E[e][0]==v];k=len(outs);keep=set(line)
        for e in outs: keep.add(e);keep|=reachE[E[e][1]]
        # outer face: left of the top arc walked from port m to port 1
        st=(1,('L',1)) if False else (m,('I',0))
        f=trace(P2,(m,('I',0)),keep) if True else None
        at=[(i,w,e) for i,(w,e) in enumerate(f) if w==v]
        assert len(at)==1,('outer corner',v,at)
        i,_,e=at[0];prev=f[i-1][1]                      # comes in by prev, leaves by e; face on the left
        # top arc from m to 1, outer region on its left (below the arc): walk goes up from the left end, so it arrives by the leftmost edge
        if k>1: assert prev!=e
        j=c.index(prev);cc=c[j:]+c[:j];o=[x for x in cc if E[x][0]==v]
        assert o[0]==prev and o[-1]==e,(o,prev,e)
        gaps=[[] for _ in range(k+1)];q=0
        for x in cc:
            if E[x][0]==v: q+=1
            else: gaps[q].append(x)
        assert not gaps[0]
        row=[(v,i) for i in range(1,k+1)];Q.full[v]=row[0]
        for i in range(k-1):
            r=('R',v,i+1);E[r]=(row[i],row[i+1])
        for i in range(k):
            r=[]
            if i>0: r.append(('R',v,i))
            if i>0: r+=gaps[i]
            r.append(o[i])
            if i<k-1: r.append(('R',v,i+1))
            if i==0: r+=gaps[k]
            rot[row[i]]=r;E[o[i]]=(row[i],E[o[i]][1])
            for x in (gaps[i] if i>0 else [])+(gaps[k] if i==0 else []): E[x]=(E[x][0],row[i])
        del rot[v]
        for i in range(k-1,-1,-1):
            n=row[i];reachE[n]={o[i]}|reachE[E[o[i]][1]]
            if i<k-1: reachE[n]|={('R',v,i+1)}|reachE[row[i+1]]
            order.append(n)
    Q.rot=rot;Q.E=E;Q.order=order;return Q
def reach(P):
    R={};out=collections.defaultdict(list)
    for e,(a,b) in P.E.items():
        if isE(e): out[a].append((e,b))
    for v in P.order:
        R[v]=(1<<v) if isinstance(v,int) and v<=P.m else 0
        for e,b in out[v]: R[v]|=R[b]
    return R,out
def bimodal(P):
    for v,c in P.rot.items():
        if isinstance(v,int): continue
        s=[P.E[e][0]==v for e in c];assert sum(s[i]!=s[i-1] for i in range(len(s)))<=2,('bimodal',v,s)
def worldsR(P,out):
    """worlds of a right normal form; returns gap[v] (port s: the gap just after s; 0 = far left), dead set, blind: v -> (w1,w2)"""
    m=P.m;E=P.E;line={e for e in E if not isE(e)};gap={};blind={};dead=set();deleted=set();worlds=[]
    def rec(I,bedges,start,s,Lset,depth):
        # I nodes inside, bedges boundary edges (arrows) + line; start: dart whose left face is the corner
        I=set(I)
        for v in I:
            for e,b in out[v]:
                if b in Lset: deleted.add(e)
        ch=True;live=set(I)
        for v in P.order:
            if v in I and not any(e not in deleted and (b in live or b not in I) for e,b in out[v]): live.discard(v)
        for v in I-live:
            dead.add(v)
            for e,b in out[v]: deleted.add(e)
        keep=set(line)|set(bedges)
        for v in live:
            for e,b in out[v]:
                if e not in deleted and (b in live or b not in I): keep.add(e)
        f=trace(P,start,keep);V=[v for v,_ in f if v in live];H=set();st=list(V)
        while st:
            v=st.pop()
            if v in H: continue
            H.add(v)
            for e,b in out[v]:
                if e in keep and b in live: st.append(b)
        for v in H: gap[v]=s
        worlds.append((depth,s,len(V),len(H)))
        rest=live-H
        if not rest: return
        k2=set(line)|set(bedges)|{e for v in H for e,b in out[v] if e in keep}
        groups=collections.defaultdict(set);facekey={}
        faces=[]
        for v in rest:
            w=v;e=None
            while w in rest:
                e,b=next((e,b) for e,b in out[w] if e in keep);w=b
            c=P.rot[w];i=c.index(e)
            # face containing the sector of e at w: first k2 edge counterclockwise... the face left of the dart leaving w by the first k2 edge clockwise from e
            j=i
            while True:
                j-=1
                if c[j] in k2: break
            d=(w,c[j])
            if d not in facekey:
                fc=trace(P,d,k2);n=len(faces);faces.append(fc)
                for x in fc: facekey[x]=n
            groups[facekey[d]].add(v)
        for n,g in groups.items():
            fc=faces[n]
            src=[i for i,(v,e) in enumerate(fc) if isE(e) and E[e][0]==v and isE(fc[i-1][1]) and E[fc[i-1][1]][0]==v]
            segs=[i for i,(v,e) in enumerate(fc) if not isE(e)]
            assert len(src)==1,('apex',len(src),[(v,e) for v,e in fc]);assert not segs or segs[-1]-segs[0]==len(segs)-1 or True
            i=src[0];fc=fc[i:]+fc[:i]                     # starts at the apex, leaves by the left wall (face on the left = counterclockwise)
            if segs:
                j=next(j for j,(v,e) in enumerate(fc) if not isE(e));s2=fc[j][0];assert E[fc[j][1]][0]==s2,'direction'
                L={v for v,_ in fc[1:j+1]}
                rec(g,[e for _,e in fc if isE(e)],fc[0],s2,L,depth+1)
            else:
                j=next(j for j,(v,e) in enumerate(fc) if E[e][0]!=v)   # lowest point
                Lw=[v for v,_ in fc[1:j+1]];Rw=[v for v,_ in fc[j:]][::-1]
                for v in g:
                    see=set();st=[v];hit=set()
                    while st:
                        x=st.pop()
                        if x in see: continue
                        see.add(x)
                        for e,b in out[x]:
                            if e in deleted: continue
                            if b in g: st.append(b)
                            else: hit.add(b)
                    assert fc[0][0] not in hit,'edge to the apex'
                    a=[x for x in Lw if x in hit][:1];b=[x for x in Rw if x in hit][:1];assert a or b;assert hit<=set(Lw)|set(Rw)
                    blind[v]=(a+b)
    I=[v for v in P.order if not isinstance(v,int)]
    rec(I,[],(m,('I',0)),0,set(),0)
    return gap,blind,dead,worlds
def half(P):
    """right half: for every node of D a set of representatives with their right ports"""
    Q=normal(P);bimodal(Q);R,out=reach(Q);gap,blind,dead,ws=worldsR(Q,out)
    def own(n): return R[n]&~((1<<(gap[n]+1))-1) if n in gap else 0
    return Q,R,gap,blind,dead,own,ws
def rev(x,m): return sum(1<<(m+1-i) for i in range(1,m+1) if x>>i&1)
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));mr=eval(sys.argv[3]);nr=eval(sys.argv[4]);dang=float(sys.argv[5]);wide=float(sys.argv[6]);C=collections.Counter();t0=time.time();shown=0
    while time.time()-t0<T:
        G=rand_inst(rng.randint(*mr),rng.randint(*nr),rng,dang,wide);P=from_inst(G);m=P.m;R,_=reach(P);C['maps']+=1
        Qr,Rr,gr,br,dr,or_,wr=half(P);Ql,Rl,gl,bl,dl,ol_,wl=half(mirror(P))
        C['depth',max(w[0] for w in wr)]+=1
        for a in P.order:
            if a<=m: continue
            x=Rr[Qr.full[a]];y=rev(Rl[Ql.full[a]],m)
            C['N ok' if x|y==R[a] else 'N BAD']+=1
            fr=Qr.full[a];fl=Ql.full[a]
            k=('r:'+('blind' if fr in br else 'dead' if fr in dr else 'open'),'l:'+('blind' if fl in bl else 'dead' if fl in dl else 'open'))
            rr=br.get(fr,[fr]);rl=bl.get(fl,[fl]);got=0
            for n in rr: got|=(1<<n) if isinstance(n,int) else or_(n)
            for n in rl: got|=(1<<(m+1-n)) if isinstance(n,int) else rev(ol_(n),m)
            assert got&~R[a]==0
            C[k+(('covered' if got==R[a] else 'MISSING'),)]+=1
            if got!=R[a] and shown<3 and G['N']-m<9: shown+=1;print('missing',a,k,bin(R[a]),bin(got),'out',{v:G['out'][v] for v in range(m+1,G['N']+1)},'m',m)
    for k in sorted(C,key=str): print(k,C[k])
