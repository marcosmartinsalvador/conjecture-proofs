"""PROOF.md, C5.  For every node x: D = first common vertex (not x0) of the T-path and the T'-path of x.
Z: R(D).  B1(x): ports e, not e <= D, with an edge p -> y, e <= p, not D <= p, y on the T-path of x below D, y = x or the edge comes before the
next path edge (clockwise from the edge that enters y).  B2(x): the same in the mirror image.
Cover: R(x) = R(D) + B1(x) + B2(x).   (AX) p<e<q, p,q in P(x), e in P(n) - P(x), z in P(n) outside [p,q]  =>  z in P(x) and rho(n) < rho(x).
usage: ax.py seconds seed mode"""
from climb import *
from tri import tri
def sets(M):
    E,rot,order,m,I,F=M[:6];p1,e1,q1,p2,e2,q2,R,rev=I;_,_,_,en1=O.words(E,rot,1);_,_,_,en2=O.words(E,rot,-1)
    def path(v,par):
        r=[v]
        while par[r[-1]]!=0: r.append(par[r[-1]])
        return r[::-1]
    Z={};B=[{},{}];Dd={};f=lambda p:F[p] if p>m else 1<<p
    for x in order:
        if x<=m: continue
        W=path(x,q1);V=path(x,q2);s=set(V);D=next(v for v in W if v in s);Dd[x]=D;Z[D]=f(D)
        for k,(W_,en,sg) in enumerate(((W,en1,1),(V,en2,-1))):
            a=0;i=W_.index(D)
            for j in range(i+1,len(W_)):
                y=W_[j];c=rot[y][::sg];t=c.index(en[y]);c=c[t:]+c[:t];lim=c.index(en[W_[j+1]]) if j+1<len(W_) else len(c)
                for g in c[1:lim]:
                    if E[g][1]==y and D not in R and 0: pass
                    if E[g][1]==y and E[g][0] not in R[D]: a|=f(E[g][0])
            B[k][x]=a&~f(D)
    rho=({v:(-p1[v],) for v in order},{v:(e1[v],-p1[v]) for v in order},{v:(e2[v],-p2[v]) for v in order})
    return Z,B[0],B[1],Dd,rho,f
def ax(P,rho,C,nm):
    for x,S in P.items():
        b=bits(S)
        for p,q in zip(b,b[1:]):
            if q==p+1: continue
            ins=((1<<q)-1)&~((1<<(p+1))-1);out=~((1<<(q+1))-1)|((1<<p)-1)
            for n,Q in P.items():
                if Q&ins and Q&out: C[nm,'AX',not (Q&out&~S) and rho[n]<rho[x]]+=1
def check(M,C):
    order,m=M[2],M[3];Z,B1,B2,Dd,rho,f=sets(M)
    for x in B1: C['cover',f(x)==f(Dd[x])|B1[x]|B2[x]]+=1
    ax(Z,rho[0],C,'Z');ax(B1,rho[1],C,'B1');ax(B2,rho[2],C,'B2')
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        if sys.argv[3]=='r': check(analyse(tri(rng,rng.randint(4,24),rng.randint(5,12),rng.random()<.8,rng.choice([1,.9,.7]),rng.choice([1,.6,.3,.2]),rng.choice([0,.2,.5,1]))),C);C['maps']+=1
        else:
            for A in climb(rng): check(A,C);C['maps']+=1
    for k,v in sorted(C.items(),key=str): print(k,v)
