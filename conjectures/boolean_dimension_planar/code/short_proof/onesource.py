"""One source: are six linear orders enough?  T = left-first words, T' mirrored; L3, L4 = smallest word reached; NL, NR = L3, L4 with b moved before its first dangerous u.
usage: onesource.py seconds seed"""
import sys,random,time,collections
sys.path.insert(0,'..');sys.setrecursionlimit(10000)
from v3 import from_inst,isE
from arch import gen
def build(G):
    """reverse a line form and add the source 0 below the line; rot = clockwise lists of (edge)"""
    P=from_inst(G);m=P.m;E={};rot={}
    for e,(a,b) in P.E.items():
        if isE(e): E[e]=(b,a)
    for p in range(1,m+1): E[('S',p)]=(0,p)
    for v,c in P.rot.items():
        if v>m: rot[v]=[e for e in c[::-1] if isE(e)]
    for p in range(1,m+1):
        c=P.rot.get(p,[]);ea=('L',p) if p<m else ('I',0);we=('L',p-1) if p>1 else ('I',0);k=c.index(ea);c=c[k:]+c[:k];assert c[-1]==we
        rot[p]=c[1:-1][::-1]+[('S',p)]
    rot[0]=[('S',p) for p in range(1,m+1)]
    order=[0]+[v for v in P.order]
    return E,rot,order,m
def words(E,rot,sgn):
    """left-first search: preorder number and end of the subtree; sgn=1 clockwise"""
    pre={};end={};par={};ent={}
    def go(v,e):
        pre[v]=len(pre);c=rot[v][::sgn]
        if e is not None: k=c.index(e);c=c[k:]+c[:k]
        for x in c:
            if E[x][0]==v and E[x][1] not in pre: par[E[x][1]]=v;ent[E[x][1]]=x;go(E[x][1],x)
        end[v]=len(pre)
    go(0,None);return pre,end,par,ent
def acyclic(V,S):
    deg={v:0 for v in V}
    for a in S:
        for b in S[a]: deg[b]+=1
    st=[v for v in V if deg[v]==0];n=0
    while st:
        v=st.pop();n+=1
        for b in S.get(v,()):
            deg[b]-=1
            if deg[b]==0: st.append(b)
    return n==len(V)
BK=[99]
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();sh=0
    while time.time()-t0<T:
        G=gen(rng);E,rot,order,m=build(G);topo={v:i for i,v in enumerate(order)};C['maps']+=1
        assert len(order)==len(rot)
        p1,e1,q1,en1=words(E,rot,1);p2,e2,q2,en2=words(E,rot,-1)
        if len(p1)!=len(order): C['not all reached']+=1;continue
        R={v:{v} for v in order}
        kids=collections.defaultdict(list)
        for e,(a,b) in E.items(): kids[a].append(b)
        for v in order[::-1]:
            for b in kids[v]: R[v]|=R[b]
        for v in order:
            for b in kids[v]: assert topo[v]<topo[b]
        l3={v:(min(p1[z] for z in R[v]),topo[v]) for v in order};l4={v:(min(p2[z] for z in R[v]),topo[v]) for v in order}
        J=collections.defaultdict(list)
        for b in order:
            for u in order:
                if u==b: continue
                a1=p1[u]<=p1[b]<e1[u];a2=p2[u]<=p2[b]<e2[u]
                if a1 or a2: assert b in R[u];continue
                ok=p1[b]<p1[u] and p2[b]<p2[u] and not p1[b]<=p1[u]<e1[b] and not p2[b]<=p2[u]<e2[b] and l3[u]<l3[b] and l4[u]<l4[b]
                if b in R[u]: assert ok
                if ok: J[b].append(u)
        # shadow depth: number of reversing elements on both W and W'
        sd={}
        def path(v,par):
            r=[v]
            while r[-1]!=0: r.append(par[r[-1]])
            return r[::-1]
        for v in order:
            A=path(v,q1);B=path(v,q2);n=0;sA=set(A)
            for i,c in enumerate(B[1:-1],1):
                if c in sA:
                    k=A.index(c);e=en1[c];f=en2[c]
                    if e!=f:
                        cc=rot[c];j=cc.index(e);cc=cc[j:]+cc[:j];o=en1[A[k+1]]
                        if cc.index(o)>cc.index(f): n+=1
            sd[v]=n
        E4={(x,t):collections.defaultdict(set) for x in 'LR' for t in (0,1)}
        for b in J:
            D=[u for u in J[b] if b not in R[u]];K=[u for u in J[b] if b in R[u]]
            C['dangerous']+=len(D);C['comparable inside']+=len(K)
            for u in D: E4['L',sd[u]%2][b].add(u);E4['R',sd[u]%2][b].add(u)
            for u in K:
                l=not any(l3[d]<l3[u] for d in D if sd[d]==sd[u]);r=not any(l4[d]<l4[u] for d in D if sd[d]==sd[u])
                if l: E4['L',sd[u]%2][u].add(b)
                if r: E4['R',sd[u]%2][u].add(b)
                C['K',l,r]+=1
                if not l and not r and len(order)<BK[0]:
                    BK[0]=len(order);print('BADK',{k:v for k,v in G['out'].items() if v},'m',m,'u',u,'b',b,'D',[(d,sd[d],l3[d],l4[d],'p',p1[d],p2[d]) for d in D],'u:',sd[u],l3[u],l4[u],p1[u],p2[u],'b:',sd[b],l3[b],l4[b],p1[b],p2[b])
        for k in E4: C['acyclic',acyclic(order,E4[k])]+=1
    print(dict(sorted(C.items(),key=str)))
