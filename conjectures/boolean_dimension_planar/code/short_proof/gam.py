"""One source, rule with the reversal tree.  Gamma-parent of v = last reversing common vertex of W(v), W'(v).
key L(v) = list of lambda along Gamma path; u<b iff above in T or T', or (b left in T, right in T', L(u)<L(b), L'(u)<L'(b)).
usage: gam.py seconds seed"""
import sys,random,time,collections
import onesource as O
def info(E,rot,order):
    p1,e1,q1,en1=O.words(E,rot,1);p2,e2,q2,en2=O.words(E,rot,-1)
    kids=collections.defaultdict(list)
    for a,b in E.values(): kids[a].append(b)
    R={v:{v} for v in order}
    for v in order[::-1]:
        for b in kids[v]: R[v]|=R[b]
    def path(v,par):
        r=[v]
        while r[-1]!=0: r.append(par[r[-1]])
        return r[::-1]
    rev={}
    for v in order:
        A=path(v,q1);B=path(v,q2);sA=set(A);r=[]
        for i,c in enumerate(B[1:-1],1):
            if c in sA:
                k=A.index(c);e=en1[c];f=en2[c]
                if e!=f:
                    cc=rot[c];j=cc.index(e);cc=cc[j:]+cc[:j];o=en1[A[k+1]]
                    if cc.index(o)>cc.index(f): r.append(c)
        rev[v]=r
    return p1,e1,q1,p2,e2,q2,R,rev
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[99,None]
    while time.time()-t0<T:
        G=O.gen(rng);E,rot,order,m=O.build(G);C['maps']+=1;topo={v:i for i,v in enumerate(order)}
        p1,e1,q1,p2,e2,q2,R,rev=info(E,rot,order)
        l={v:min(p1[z] for z in R[v]) for v in order};l2={v:min(p2[z] for z in R[v]) for v in order}
        K={v:[(l[x],topo[x]) for x in rev[v]+[v]] for v in order};K2={v:[(l2[x],topo[x]) for x in rev[v]+[v]] for v in order}
        for v in order: C['depth',len(rev[v])]+=1
        for b in order:
            for u in order:
                if u==b or p1[u]<=p1[b]<e1[u] or p2[u]<=p2[b]<e2[u]: continue
                J=p1[b]<p1[u] and p2[b]<p2[u] and not p1[b]<=p1[u]<e1[b] and not p2[b]<=p2[u]<e2[b]
                t=b in R[u]
                if not J: assert not t;continue
                a=K[u]<K[b] and K2[u]<K2[b]
                g=rev[b][:len(rev[u])]==rev[u]
                C['J',t,a,g]+=1
                if t!=a and len(order)<ex[0]: ex[0]=len(order);ex[1]=(u,b,t,rev[u],rev[b],{x:y for x,y in E.items()},rot)
    for k,v in sorted(C.items(),key=str): print(k,v)
    print(ex)
