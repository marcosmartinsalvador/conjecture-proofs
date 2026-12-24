# Exact brute force check of the weights. lines: words over {0..n-1,'x','y'} (y = n-1-x), up to flipping.
from fractions import Fraction as Fr
from itertools import product
import sys
def check(n,d):
    m=n//2; N=n**d
    cls=lambda v: min(v,n-1-v)          # class; the centre of an odd board is class m
    def z(cs): return m-len({cls(v) for v in cs if cls(v)<m})
    def G(p):
        cnt={}
        for v in p: cnt[cls(v)]=cnt.get(cls(v),0)+1
        M=sum(1 for t,c in cnt.items() if t<m and c>=2)
        return Fr(M,z(p)+1)
    pts=list(product(range(n),repeat=d))
    g=[{} for _ in range(d+1)]
    for p in pts: g[d][p]=G(p)
    for i in range(d-1,-1,-1):
        for q in product(range(n),repeat=i): g[i][q]=sum(g[i+1][q+(v,)] for v in range(n))/n
    load={p:Fr(0) for p in pts}; mn=Fr(9); nl=0
    for w in product(list(range(n))+['x','y'],repeat=d):
        act=[i for i in range(d) if w[i] in('x','y')]
        if not act or w[act[0]]=='y': continue
        nl+=1
        at=lambda v: tuple(v if c=='x' else n-1-v if c=='y' else c for c in w)
        tot=Fr(0)
        if len(act)>=2:
            used={cls(c) for c in w if c not in('x','y')}
            free=[v for v in range(n) if cls(v)<m and cls(v) not in used]
            for v in free: x=Fr(2,len(free)); load[at(v)]+=x; tot+=x
        else:
            i=act[0]
            for v in range(n):
                p=at(v); x=Fr(2,n)-g[i+1][p[:i+1]]+g[i][p[:i]]
                mn=min(mn,x); load[p]+=x; tot+=x
        assert tot==2,(w,tot)
    assert 2*nl==(n+2)**d-n**d
    L=set(load.values())
    print(f"n={n} d={d} half={m} loads={sorted(L)[:3]} expected={Fr((n+2)**d-n**d,N)} smallest straight weight={mn} ok={len(L)==1 and mn>=0}",flush=True)
for d,ns in((1,range(2,8)),(2,range(2,14)),(3,range(4,14)),(4,range(6,12)),(5,range(8,10))):
    for n in ns: check(n,d)
