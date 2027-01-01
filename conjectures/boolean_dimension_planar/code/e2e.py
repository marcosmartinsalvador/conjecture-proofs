"""From a random planar acyclic digraph to the final answer: x0, B = all above x0, A = the rest below B. Leftmost and rightmost tree, exits, cut along the tree, line forms, rule. Compared with the true order.
usage: e2e.py seconds seed"""
import random,sys,time,collections,math
from v3 import M,mirror,isE
from full3 import whole_map
def rand_planar(n,rng,keep,slope):
    pts=[(rng.random(),rng.random()) for _ in range(n)];E=[]
    def o(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])>0
    def cross(a,b,c,d):
        if len({a,b,c,d})<4: return False
        a,b,c,d=pts[a],pts[b],pts[c],pts[d];return o(a,b,c)!=o(a,b,d) and o(c,d,a)!=o(c,d,b)
    for _,a,b in sorted((math.dist(pts[a],pts[b]),a,b) for a in range(n) for b in range(a)):   # greedy triangulation
        if len(E)>=3*n-6: break
        if not any(cross(a,b,c,d) for c,d in E): E.append((a,b))
    h=[slope*p[1]+rng.random() for p in pts];arcs=[(a,b) if h[a]<h[b] else (b,a) for a,b in E if rng.random()<keep]
    rot={v:[] for v in range(n)}
    for i,(a,b) in enumerate(arcs):
        for u,w in ((a,b),(b,a)): rot[u].append((math.atan2(pts[w][1]-pts[u][1],pts[w][0]-pts[u][0]),i))
    return arcs,{v:[i for _,i in sorted(l)] for v,l in rot.items()}        # counterclockwise
def up(n,arcs):
    out=[[] for _ in range(n)]
    for a,b in arcs: out[a].append(b)
    U={}
    def go(v):
        if v not in U:
            s={v}
            for w in out[v]: s|=go(w)
            U[v]=s
        return U[v]
    for v in range(n): go(v)
    return U
def tree_answers(arcs,rot,x0,ref,Bs,As,C):
    """leftmost tree from x0 (ref = index in rot[x0] before which the walk starts), line form, both halves. Returns contour data and for every a the set of b reported"""
    first={};last={};ports=[];clock=0;path={}
    def walk(v,pe,anc):
        nonlocal clock
        clock+=1;first[v]=clock;path[v]=anc+[v];c=rot[v]
        k=c.index(pe) if pe is not None else ref
        # clockwise from the edge we came by (left first)
        order=[c[(k-i)%len(c)] for i in range(1,len(c))] if pe is not None else [c[(k-1-i)%len(c)] for i in range(len(c))]
        for e in order:
            a,b=arcs[e]
            if a==v and b in Bs and b not in first: tree.add(e);walk(b,e,path[v])
            elif b==v and a in As: clock+=1;ports.append((clock,e,v))
        clock+=1;last[v]=clock
    tree=set();walk(x0,None,[]);assert set(first)==Bs
    m=len(ports)+2;P=M(m)
    for x in range(1,m): P.E[('L',x)]=(x,x+1)
    P.E[('I',0)]=(m,1);num={e:i+2 for i,(_,e,_) in enumerate(ports)};name=lambda v:m+1+v
    for i in range(1,m+1): P.rot[i]=[('L',i) if i<m else ('I',0)]+([('E',ports[i-2][1])] if 1<i<m else [])+[('L',i-1) if i>1 else ('I',0)]
    for a in As: P.rot[name(a)]=[('E',e) for e in rot[a] if arcs[e][1] in As or arcs[e][1] in Bs]
    for e,(a,b) in enumerate(arcs):
        if a in As and (b in As or b in Bs): P.E[('E',e)]=(name(a),name(b) if b in As else num[e])
    top=[];seen=set()
    def post(a):
        if a in seen: return
        seen.add(a)
        for e in rot[a]:
            if arcs[e][0]==a and arcs[e][1] in As: post(arcs[e][1])
        top.append(a)
    for a in As: post(a)
    P.order=list(range(1,m+1))+[name(a) for a in top];ans={a:set() for a in As}
    for side in (0,1):
        # right halves [e,last t]; left halves are right halves in the mirror
        if side==0: T=[t for t,_,_ in ports];En=[last[t] for _,_,t in ports];bt={b:first[b] for b in Bs};Q=P
        else: T=[-t for t,_,_ in ports][::-1];En=[-first[t] for _,_,t in ports][::-1];bt={b:-first[b]-.5 for b in Bs};Q=mirror(P)
        big=10**9;T=[-big]+T+[big];f=[0]*(m+1);clos=[[] for _ in range(m+1)]
        for i in range(1,m+1):
            en=En[i-2] if 1<i<m else T[i-1]+.1
            f[i]=max(j for j in range(1,m+1) if T[j-1]<en)
        for i in sorted(range(1,m+1),key=lambda i:(En[i-2] if 1<i<m else T[i-1]+.1,-i)): clos[f[i]].append(i)
        r,Bp=whole_map(Q,f,clos,C)
        ev=sorted(T+[En[i-2] if 1<i<m else T[i-1]+.1 for i in range(1,m+1)])
        for b in Bs:
            # b at its first visit; in the mirror the end of a left half is the first visit itself, so b = t counts as inside
            k=sum(1 for t in ev if t<bt[b]);q=Bp[k]
            for a in As:
                if q in r[name(a)]: ans[a].add(b)
    return ports,first,path,ans
def test(n,rng,C):
    arcs,rot=rand_planar(n,rng,rng.choice([.4,.6,.8,1]),rng.choice([0,0,1,3]));U=up(n,arcs);ind=[0]*n
    for a,b in arcs: ind[b]+=1
    S=[v for v in range(n) if ind[v]==0 and len(U[v])>2]
    if not S: return
    x0=rng.choice(S);Bs=U[x0];As={v for v in range(n) if v not in Bs and U[v]&Bs}
    if not As: return
    arcs2=[(a,b) for a,b in arcs];ok=lambda e:(arcs[e][0] in As or arcs[e][0] in Bs) and (arcs[e][1] in As or arcs[e][1] in Bs)
    rot={v:[e for e in l if ok(e)] for v,l in rot.items()};ref=rng.randrange(len(rot[x0]));C['maps']+=1
    res=[]
    # mirror image of the whole map for the rightmost tree
    rm={v:l[::-1] for v,l in rot.items()}
    for ro,rf in ((rot,ref),(rm,(len(rot[x0])-ref)%len(rot[x0]))): res.append(tree_answers(arcs,ro,x0,rf,Bs,As,C))
    N={a:{y for x,y in arcs if y in Bs and x in As and x in U[a]} for a in As}            # entries into B by paths inside A
    for a in As:
        Sa=[b for b in U[a]&Bs if not any(c!=b and b in U[c] for c in U[a]&Bs)];got=set()
        for ports,first,path,ans in res:
            assert ans[a]<=U[a]&Bs,'false pair';tr={b for b in Bs if any(s in path[b] for s in N[a])};assert ans[a]==tr,('tree part',sorted(tr-ans[a]),sorted(ans[a]-tr));got|=ans[a];C['tree pairs']+=len(ans[a])
            # contacts in the contour: corners where the contracted star of a arrives; first and last contact = smallest and largest first visit among S(a)
            o=sorted(Sa,key=lambda s:first[s]);got|=U[o[0]]|U[o[-1]]
        C['true pairs']+=len(U[a]&Bs);assert got==U[a]&Bs,'exits'
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        st=rng.getstate()
        try: test(rng.randint(8,45),rng,C)
        except AssertionError as e: bad[str(e)[:70]]+=1
    print({k:v for k,v in sorted(C.items(),key=str) if k[0]!='depth'},'deepest',max([k[1] for k in C if k[0]=='depth'],default=0),'BAD',dict(bad))
