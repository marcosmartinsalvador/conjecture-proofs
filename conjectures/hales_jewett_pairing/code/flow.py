# n^d tic-tac-toe: is there a pairing draw?  exact max flow on orbits (points by multiplicity type, lines by (active, type))
import sys
from math import factorial, comb
from collections import deque, Counter
from functools import lru_cache
sys.setrecursionlimit(10000)
def parts(n,k,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    if k==0: return
    for x in range(min(n,mx),0,-1):
        for r in parts(n-x,k-1,x): yield (x,)+r
def arr(c,m):  # placements of the parts on m classes
    r=factorial(m)//factorial(m-len(c))
    for v in Counter(c).values(): r//=factorial(v)
    return r
def multi(d,c0,c):
    r=factorial(d)//factorial(c0)
    for x in c: r//=factorial(x)
    return r
class Dinic:
    def __init__(s,n): s.g=[[] for _ in range(n)]; s.n=n
    def add(s,u,v,c): s.g[u].append([v,c,len(s.g[v])]); s.g[v].append([u,0,len(s.g[u])-1])
    def flow(s,S,T):
        f=0
        while True:
            lev=[-1]*s.n; lev[S]=0; q=deque([S])
            while q:
                u=q.popleft()
                for v,c,_ in s.g[u]:
                    if c and lev[v]<0: lev[v]=lev[u]+1; q.append(v)
            if lev[T]<0: s.lev=lev; return f
            it=[0]*s.n
            def dfs(u,b):
                if u==T: return b
                tot=0
                while it[u]<len(s.g[u]):
                    e=s.g[u][it[u]]
                    if e[1] and lev[e[0]]==lev[u]+1:
                        x=dfs(e[0],min(b-tot,e[1]))
                        if x: e[1]-=x; s.g[e[0]][e[2]][1]+=x; tot+=x
                        if tot==b: return tot
                    it[u]+=1
                return tot
            f+=dfs(S,1<<4000)
def build(d,n):
    m=n//2; odd=n%2
    P={}
    for c0 in range(d+1 if odd else 1):
        for c in parts(d-c0,m): P[(c0,c)]=multi(d,c0,c)*2**(d-c0)*arr(c,m)
    L={}
    for a in range(1,d+1):
        for c0 in range(d-a+1 if odd else 1):
            for c in parts(d-a-c0,m):
                L[(a,c0,c)]=comb(d,a)*multi(d-a,c0,c)*2**(d-a-c0)*arr(c,m)*2**(a-1)
    assert sum(P.values())==n**d and 2*sum(L.values())==(n+2)**d-n**d
    return P,L,m,odd
def nb(l,m,odd):
    a,c0,c=l; out=set()
    if odd: out.add((c0+a,c))
    for i in range(len(c)):
        x=list(c); x[i]+=a; out.add((c0,tuple(sorted(x,reverse=True))))
    if len(c)<m: out.add((c0,tuple(sorted(c+(a,),reverse=True))))
    return out
def test(d,n,ratio=False):
    P,L,m,odd=build(d,n)
    pi={p:i for i,p in enumerate(P)}; N=len(P)
    D=Dinic(N+len(L)+2); S=N+len(L); T=S+1
    tl=sum(L.values()); tp=n**d
    for p,i in pi.items(): D.add(i,T,P[p]*(tl if ratio else 1))
    for j,l in enumerate(L):
        D.add(S,N+j,L[l]*(tp if ratio else 2))
        for q in nb(l,m,odd): D.add(N+j,pi[q],1<<3000)
    f=D.flow(S,T); need=tl*tp if ratio else 2*tl
    res=(f==need)
    viol=None
    if not res: viol=[l for j,l in enumerate(L) if D.lev[N+j]>=0]
    return res,viol,len(P),len(L)
if __name__=="__main__":
    d0,d1=int(sys.argv[1]),int(sys.argv[2])
    for d in range(d0,d1+1):
        n=1
        while 2*n**d<(n+2)**d: n+=1
        out=[]
        for k in range(n,n+2):
            a=test(d,k); b=test(d,k,True)
            out.append((k,"pairing" if a[0] else "NO PAIRING","ratio ok" if b[0] else "ratio fails",b[1][:4] if b[1] else ""))
        print(d,n,round((2*n**d-(n+2)**d)/n**d,5),a[2:],out,flush=True)
