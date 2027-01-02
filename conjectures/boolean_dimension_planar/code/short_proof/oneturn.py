"""Nodes with one turn d: S(w) = R(w) minus R(d).  Inside one gap of R(d)?  ARCH and windows for the family of the S(w)?
usage: oneturn.py seconds seed"""
from noturn import *
def archbad(fam):
    c=0;fam=sorted(set(fam));B={x:bits(x) for x in fam}
    for x in fam:
        for a,b in zip(B[x],B[x][1:]):
            if b==a+1: continue
            ins=((1<<b)-1)&~((1<<(a+1))-1);out=~((1<<(b+1))-1)|((1<<a)-1)
            for n in fam:
                if n&ins and n&out&~x: c+=1
    return c
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[]
    while time.time()-t0<T:
        G=O.gen(rng);E,rot,order,m,I,F=setup(G);rev=I[7];C['maps']+=1
        N=[v for v in order if v>m];S=[];byd=collections.defaultdict(list)
        for v in N:
            if len(rev[v])==1:
                d=rev[v][0];s=F[v]&~F[d];C['S empty',s==0]+=1;assert F[d]&~F[v]==0
                if s:
                    a=bits(s);C['one gap',not any(a[0]<e<a[-1] for e in bits(F[d]))]+=1;S.append(s);byd[d].append(s)
        Z=[F[v] for v in N if not rev[v]]
        C['ARCH no turn bad']+=archbad(Z)
        if S:
            C['ARCH S bad']+=archbad(S)
            for n,(s,t) in windows(S).items(): C['S','window' if s<t else 'NO window']+=1
            for d,X in byd.items():
                C['ARCH S one d bad']+=archbad(X)
                for n,(s,t) in windows(X).items(): C['S one d','window' if s<t else 'NO window']+=1
    for k,v in sorted(C.items(),key=str): print(k,v)
