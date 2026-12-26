"""the master design D(P,u,R): points (x,y), x in the product of the fields in P (increasing), y one of the layers 0..len(R)-1, layer j cut to its first R[j] points, and infinity = -1.
blocks: ('line', with infinity), ('layer', with infinity), ('circle', without infinity).  fields: primes only here (enough for a test)"""
import itertools
from collections import Counter,defaultdict
def form(p):
    """x^2 + s x y + n y^2 without a zero: s = -1, n = -c with a^2 - a != c for all a"""
    c=next(c for c in range(p) if all((a*a-a-c)%p for a in range(p))); return lambda x,y:(x*x-x*y-c*y*y)%p
def design(P,R):
    P=sorted(P); L=len(R); assert L<=P[0]; X=list(itertools.product(*map(range,P))); w=len(X); assert all(r<=w for r in R); keep={(x,y) for y in range(L) for x in X[:R[y]]}; num={q:i for i,q in enumerate(sorted(keep,key=lambda q:(q[1],q[0])))}; blocks=[]
    lines=list(itertools.product(*[[(a,b) for a in range(p) for b in range(p)] for p in P]))
    for l in lines: blocks.append(('line',[num[q] for y in range(L) for q in [(tuple((a*y+b)%p for (a,b),p in zip(l,P)),y)] if q in num]+[-1]))
    for y in range(L): blocks.append(('layer',[num[x,y] for x in X[:R[y]]]+[-1]))
    for i,p in enumerate(P):
        Q=form(p); circ=[]
        for b,c,d in itertools.product(range(p),repeat=3):
            C=[(x,y) for y in range(p) for x in range(p) if (Q(x,y)+b*x+c*y+d)%p==0]
            if len(C)>1: assert len(C)==p+1; circ.append(C)
        before=list(itertools.product(*[[(a,b) for a in range(q) for b in range(q)] for q in P[:i]])); 
        for C in circ:
            z=[None if j==p else j for j in range(p+1)]     # the points of C numbered by F_p and one more
            fam=[]
            for q in P[i+1:]:
                col=[(j if j<q else None) for j in range(p+1)]   # columns of the array of strength 3 over F_q: j or infinity
                fam.append([[(a*j*j+b*j+c)%q if j is not None else a for j in col] for a,b,c in itertools.product(range(q),repeat=3)])
            for bl in before:
                for fs in itertools.product(*fam):
                    B=[]
                    for j,(x,y) in enumerate(C):
                        if y>=L: continue
                        q=(tuple([(a*y+b)%r for (a,b),r in zip(bl,P)]+[x]+[f[j] for f in fs]),y)
                        if q in num: B.append(num[q])
                    if len(B)>2: blocks.append(('circle',B))
    return len(num),blocks,num
def check(P,R,u):
    n,bl,_=design(P,R); c=Counter(tuple(sorted(t)) for k,b in bl for t in itertools.combinations(b,3)); assert max(c.values())==1 and len(c)==(n+1)*n*(n-1)//6; s={k:sorted({len(b) for kk,b in bl if kk==k}) for k in ('line','layer','circle')}
    p1,p2=min(P),max(P); assert s['circle'][0]>=min(2*u-p+1 for p in P) and s['circle'][-1]<=p2+1; print('OK',P,R,'points',n+1,'blocks',len(bl),s,flush=True)
if __name__=='__main__':
    check([7],[7]*6,6); check([7],[7]*6+[3],6); check([5,5],[25]*4,4) if 0 else None; check([3,3],[9]*3,3); check([3,5],[15]*3,3); check([3,5],[15,15,4],2); check([5,3],[15,15,1],2); check([5,7],[35]*4+[2],4)
