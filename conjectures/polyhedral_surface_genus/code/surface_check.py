import sys, itertools
from collections import defaultdict
m=int(sys.argv[1]); M=int(sys.argv[2]) if len(sys.argv)>2 else 1
p=lambda j:M+2*j
q=int(sys.argv[3]) if len(sys.argv)>3 else 8*(M+2*m+2)
V={}
off=4*m+4
for i in range(-m,m): V[('A',i)]=(0,0,1,q**(4*i)) if i>=0 else (0,0,q**(-4*i),1)
for j in range(1,m+1):
    V[('B',j,0)]=(1,-p(j),0,q**(4*j-2)); V[('B',j,1)]=(1,-p(j)-1,0,q**(4*j-1))
    V[('C',j,0)]=(1,p(j),q**(4*j),0);    V[('C',j,1)]=(1,p(j)+1,q**(4*j+1),0)
T=[]
for e in (0,1):
    for j in range(1,m+1):
        for k in range(1,m+1):
            T.append((('A',j-k),('B',j,e),('C',k,e))); T.append((('A',j-k-1),('B',j,e),('C',k,e)))
for j in range(1,m+1):
    for i in (j-1,j-m-1): T.append((('A',i),('B',j,0),('B',j,1)))
    for i in (-j,m-j): T.append((('A',i),('C',j,0),('C',j,1)))
# combinatorics
E=defaultdict(int); L=defaultdict(list)
for t in T:
    for a,b in itertools.combinations(t,2): E[frozenset((a,b))]+=1
    for a in t: L[a].append([x for x in t if x!=a])
assert set(E.values())=={2}
for v,es in L.items():
    adj=defaultdict(list)
    for a,b in es: adj[a].append(b); adj[b].append(a)
    assert all(len(x)==2 for x in adj.values())
    s=next(iter(adj)); prev=None; cur=s; c=0
    while True:
        nx=adj[cur][0] if adj[cur][0]!=prev else adj[cur][1]
        prev,cur=cur,nx; c+=1
        if cur==s: break
    assert c==len(adj),v
chi=len(V)-len(E)+len(T); print("n",len(V),"chi",chi,"genus",(2-chi)/2,"F",len(T))
def det3(a,b,c): return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def det4(a,b,c,d):
    r=0
    for i in range(4):
        if a[i]:
            f=[tuple(x[k] for k in range(4) if k!=i) for x in (b,c,d)]
            r+=(-1)**i*a[i]*det3(*f)
    return r
def dep(vs): # 5 vectors -> dependency coefficients
    return [(-1)**i*det4(*[vs[k] for k in range(5) if k!=i]) for i in range(5)]
def meets_tri_edge(t,e): # disjoint vertex sets; cone(t) meets cone(e) nontrivially?
    c=dep([V[x] for x in t]+[V[x] for x in e])
    if all(x==0 for x in c): return None
    a=c[:3]; b=[-x for x in c[3:]]
    z=a+b
    return all(x>=0 for x in z) or all(x<=0 for x in z)
bad=0; deg=0
for t,u in itertools.combinations(T,2):
    com=set(t)&set(u)
    if len(com)==2:
        vs=list(set(t)|set(u))
        if det4(*[V[x] for x in vs])==0: print("coplanar adj",t,u); deg+=1
    elif len(com)==1:
        c=next(iter(com)); a=[x for x in t if x!=c]; b=[x for x in u if x!=c]
        d=dep([V[c]]+[V[x] for x in a]+[V[x] for x in b])
        if all(x==0 for x in d): deg+=1; continue
        z=d[1:3]+[-x for x in d[3:]]
        if all(x>=0 for x in z) or all(x<=0 for x in z): bad+=1; print("BAD1",t,u) if bad<20 else 0
    else:
        for x,y in ((t,u),(u,t)):
            for e in itertools.combinations(y,2):
                r=meets_tri_edge(x,e)
                if r is None: deg+=1
                elif r: bad+=1; print("BAD0",x,e) if bad<20 else 0
print("bad",bad,"degenerate",deg)
