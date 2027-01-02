"""S-sets of nodes with one turn in triangulation maps: windows, and how nodes without one are covered.  usage: blindS.py seconds seed"""
from noturn import *
from tri import tri
from oneturn import archbad
def fam(M):
    E,rot,order,m=M;I=info(E,rot,order);Rv=I[6];F={v:0 for v in order}
    for p in range(1,m+1):
        for v in Rv[p]: F[v]|=1<<p
    return E,rot,order,m,I,F
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[]
    while time.time()-t0<T:
        E,rot,order,m,I,F=fam(tri(rng,rng.randint(4,24),rng.randint(5,12),rng.random()<.8,rng.choice([1,.9,.7]),rng.choice([1,.6,.3,.2]),rng.choice([0,.2,.5,1])));rev=I[7];q1,q2=I[2],I[5];C['maps']+=1
        N=[v for v in order if v>m];Z=[F[v] for v in N if not rev[v]]
        C['ARCH no turn bad']+=archbad(Z)
        for n,(s,t) in windows(Z).items(): C['Z','window' if s<t else 'NO window']+=1
        for v in N:
            C['turns',len(rev[v])]+=1
            if len(rev[v])>=2: C['same set as 2nd turn',F[v]==F[rev[v][1]]]+=1
        S={v:F[v]&~F[rev[v][0]] for v in N if len(rev[v])==1};S={v:s for v,s in S.items() if s}
        if S:
            C['ARCH S bad']+=archbad(list(S.values()));W=windows(list(S.values()));bl={v for v in S if W[S[v]][0]>=W[S[v]][1]}
            for v in S:
                C['S','NO window' if v in bl else 'window']+=1
                if v in bl:
                    a=q1[v]
                    while a in bl: a=q1[a]
                    b=q2[v]
                    while b in bl: b=q2[b]
                    C['covered by first non blind T, T-prime ancestors',S.get(a,0)|S.get(b,0)==S[v]]+=1
                    C['covered by parents',S.get(q1[v],0)|S.get(q2[v],0)==S[v]]+=1
    for k,v in sorted(C.items(),key=str): print(k,v)
