"""Lemma 2 alone, where it is not trivial: B random plane digraph with one source x0 and large faces; for every face and random subsets of its corners
a point a with these contacts. Counts pairs (S,b) with |S|>=3 that the two trees do not settle."""
import random,sys,time,collections,math
import networkx as nx
from ref import Map,trace
def gen(n,rng):
    """plane map by insertion: start with an edge, repeatedly add a vertex in a face with 1-3 edges or an edge in a face; orientation by a random height; then keep what x0 reaches"""
    rot={0:[0],1:[0]};E=[(0,1)];k=2
    def faces():
        seen=set();F=[]
        for v in rot:
            for e in rot[v]:
                if (v,e) in seen: continue
                t=[];d=(v,e);x,g=d
                while True:
                    t.append((x,g));seen.add((x,g));y=E[g][0]+E[g][1]-x;c=rot[y];g=c[c.index(g)-1];x=y
                    if (x,g)==d: break
                F.append(t)
        return F
    pe=rng.choice([.1,.25,.4])
    while k<n:
        F=faces();f=rng.choices(F,[len(f)**rng.choice([0,1,1,2]) for f in F])[0]
        if rng.random()<pe and len(f)>3:
            i,j=sorted(rng.sample(range(len(f)),2));u,w=f[i][0],f[j][0]
            if u==w or any({u,w}=={*e} for e in E): continue
            g=len(E);E.append((u,w));c=rot[u];c.insert(c.index(f[i][1])+1,g);c=rot[w];c.insert(c.index(f[j][1])+1,g)
        else:
            q=rng.choices([1,2,3],[5,4,1])[0];idx=sorted(rng.sample(range(len(f)),min(q,len(f))));new=[];us=set();ins=[]
            for i in idx:
                if f[i][0] in us: continue
                us.add(f[i][0]);g=len(E);E.append((k,f[i][0]));c=rot[f[i][0]];c.insert(c.index(f[i][1])+1,g);new.append(g)
            rot[k]=new;k+=1
    return rot,E
def run(rng,C):
    rot,E=gen(rng.randint(8,26),rng);n=len(rot);mode=rng.choice([0,1,2])
    if mode==0: h={v:rng.random() for v in rot}
    else:                                   # height = distance from a vertex plus noise: few sources, long ways
        G=nx.Graph(E);d=nx.single_source_shortest_path_length(G,rng.randrange(n));h={v:d[v]+rng.random()*mode for v in rot}
    E=[(a,b) if h[a]<h[b] else (b,a) for a,b in E];out={v:[e for e in rot[v] if E[e][0]==v] for v in rot}
    R={}
    for v in sorted(rot,key=lambda v:-h[v]): R[v]={v}.union(*[R[E[e][1]] for e in out[v]])
    x0=max((v for v in rot if all(E[e][0]==v for e in rot[v])),key=lambda v:len(R[v]));B=R[x0];rot={v:[e for e in rot[v] if E[e][0] in B and E[e][1] in B] for v in B}
    if len(B)<5: return
    rf=rng.randrange(len(rot[x0]));dat={}
    for side in 'lr':
        first={};par={};t=[0]
        def go(v,e):
            first[v]=len(first);c=rot[v]
            if e is None: s=c[rf:]+c[:rf]
            else: i=c.index(e);s=c[i+1:]+c[:i]
            for g in (s[::-1] if side=='l' else s):
                a,b=E[g]
                if a==v and b not in first: par[b]=v;go(b,g)
        go(x0,None);dat[side]=(first,par)
    assert all(len(dat[s][0])==len(B) for s in 'lr')
    anc={s:{} for s in 'lr'}
    for s in 'lr':
        for b in sorted(B,key=lambda b:dat[s][0][b]): anc[s][b]={b}|(anc[s][dat[s][1][b]] if b!=x0 else set())
    seen=set();F=[]
    for v in B:
        for e in rot[v]:
            if (v,e) in seen: continue
            t=[];d=(v,e);x,g=d
            while True:
                t.append(x);seen.add((x,g));y=E[g][0]+E[g][1]-x;c=rot[y];g=c[c.index(g)-1];x=y
                if (x,g)==d: break
            F.append(sorted(set(t)-{x0}))
    C['maps']+=1
    for f in F:
        for _ in range(3):
            q=rng.choice([.5,.8,1]);X=[v for v in f if rng.random()<q];S=[s for s in X if not any(u!=s and s in R[u] for u in X)]
            if len(S)<3: continue
            C['stars']+=1;o={s:sorted(S,key=dat[s][0].get) for s in 'lr'};four={o[x][i] for x in 'lr' for i in(0,-1)}
            for b in set().union(*[R[s] for s in S]):
                if any(s in anc[x][b] for x in 'lr' for s in S): continue
                C['pairs |S|>=3 not settled by the trees']+=1;inner=0
                for x in 'lr':
                    fi=dat[x][0];k=sum(1 for s in o[x] if fi[s]<fi[b]);cell={o[x][k-1],o[x][k]} if 0<k<len(S) else {o[x][0],o[x][-1]}
                    inner+=0<k<len(S)
                    for s in S:
                        if b in R[s]: assert s in cell,('cell rule',)
                C['b in an inner cell of %d trees'%inner]+=1;C['some element of S outside the four' if len(four)<len(S) else 'four = S']+=1
                for s in S:
                    if b in R[s]: assert s in four,('Lemma 2',)
                assert inner<2 ,('both inner',)
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        try: run(rng,C)
        except AssertionError as e: bad[str(e)]+=1
    print(dict(C),'BAD',dict(bad))
