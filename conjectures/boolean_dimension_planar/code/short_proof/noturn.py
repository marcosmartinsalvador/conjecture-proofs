"""Nodes without a turn (in the digraph x0 -> ports -> reversed line form): do their port sets have windows?
usage: noturn.py seconds seed"""
import sys,random,time,collections
import onesource as O
from gam import info
from turn import windows,bits
def setup(G):
    E,rot,order,m=O.build(G);I=info(E,rot,order);Rv=I[6];F={v:0 for v in order}
    for p in range(1,m+1):
        for v in Rv[p]: F[v]|=1<<p
    return E,rot,order,m,I,F
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();t0=time.time();ex=[]
    while time.time()-t0<T:
        G=O.gen(rng);E,rot,order,m,I,F=setup(G);rev=I[7];C['maps']+=1
        N=[v for v in order if v>m]
        for v in N:
            C['turns',min(len(rev[v]),3)]+=1
            if len(rev[v])>=2: C['same set as 2nd turn',F[v]==F[rev[v][1]]]+=1
        for nm,fam in (('0',[v for v in N if len(rev[v])==0]),('01',[v for v in N if len(rev[v])<=1]),('1',[v for v in N if len(rev[v])==1]),('all',N)):
            W=windows([F[v] for v in fam])
            for n,(s,t) in W.items():
                C['family',nm,'window' if s<t else 'NO window']+=1
                if s>=t and nm=='0': ex.append((len(order),G['out'],bits(n),s,t,[bits(F[v]) for v in fam]))
    for k,v in sorted(C.items(),key=str): print(k,v)
    ex.sort(key=lambda z:z[0]);print(ex[:2])
