"""search for families with edges inside W_3, then run the test of (C3) of l11b.py on them and grow them"""
import random,sys,time,collections
from l11b import *
def insert(q,v,rng,bias):
    g=rng.randrange(len(q)+1)
    def places(step,kinds):
        ok=[g];o=set();i=g
        while (i>0 if step<0 else i<len(q)):
            u,k=q[i-1] if step<0 else q[i];i+=step
            if k in kinds: o^={u}
            if not o: ok.append(i)
        return ok
    L=places(-1,'lm');F=places(1,'mf');pick=lambda P:P[min(int(len(P)*rng.random()**bias),len(P)-1)];a,b=pick(L),pick(F)
    return q[:a]+[(v,'l')]+q[a:g]+[(v,'m')]+q[g:b]+[(v,'f')]+q[b:]
def fam(q):
    ids={};l=[];m=[];f=[];d={'l':l,'m':m,'f':f}
    for v,_ in q:
        if v not in ids: ids[v]=len(ids);l.append(0);m.append(0);f.append(0)
    for i,(v,k) in enumerate(q): d[k][ids[v]]=i+1
    return l,m,f
def evaluate(q):
    """best (score, S): score counts w in W_3(S) and edges between them, over components S of G - N[w] and of G-N[u]-N[w]"""
    l,m,f=fam(q);n=len(l);N=[set() for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if m[u]<l[v]<f[u]<m[v]: N[u].add(v);N[v].add(u)
    best=(0,None,N)
    def comps(rem):
        left=set(range(n))-rem
        while left:
            st=[left.pop()];c=set(st)
            for x in st:
                for y in N[x]&left: left.discard(y);c.add(y);st.append(y)
            yield c
    def w3(S):
        pts=sorted(x[s] for s in S for x in(l,m,f));import bisect
        h=lambda a,b:bisect.bisect(pts,a)<bisect.bisect(pts,b)
        return {w for w in range(n) if w not in S and not N[w]&S and h(l[w],m[w]) and h(m[w],f[w])}
    seen=set()
    for u in range(n):
        for w in N[u]|{u}:
            if u>w: continue
            for S in comps(N[u]|N[w]|{u,w}):
                if len(S)<3: continue
                fs=frozenset(S)
                if fs in seen: continue
                seen.add(fs);W=w3(S);e=sum(len(N[x]&W) for x in W)//2;sc=10*e+len(W)+ (0.01*len(S))
                if W and sc>best[0]: best=(sc,S,N)
    return best
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));mx=int(sys.argv[3]);mod=int(sys.argv[4]) if len(sys.argv)>4 else 3;C=collections.Counter();bad=collections.Counter();t0=time.time();pool=[]
    while time.time()-t0<T:
        if not pool or rng.random()<.1:
            q=[];
            for v in range(rng.randint(6,12)): q=insert(q,v,rng,rng.choice([.3,.6,1]))
            s=evaluate(q)[0]
        else: s,q=rng.choice(pool)
        for _ in range(40):
            p=q
            for _ in range(rng.choice([1,1,2])):
                ids=list({v for v,_ in p})
                if len(ids)>mx or (len(ids)>5 and rng.random()<.35): x=rng.choice(ids);p=[t for t in p if t[0]!=x]
                if rng.random()<.8: p=insert(p,rng.random(),rng,rng.choice([.3,.6,1,2]))
            e=evaluate(p)
            if e[0]>=s:
                if e[0]>=10 and p!=q:
                    l,m,f=fam(p);S=e[1];W={w for w in range(len(l)) if w not in S and not e[2][w]&S};A=[w for w in W if any(e[2][x]&S for x in e[2][w])];C['tests with an edge inside W3']+=1
                    try: c3(l,m,f,S,W,None,e[2],C,mod)
                    except AssertionError as x: bad[str(x)]+=1
                q,s=p,e[0]
        pool.append((s,q));pool.sort(key=lambda t:-t[0]);
        if len(pool)>12: pool.pop(rng.randrange(3,len(pool)))
        C['best score']=max(C['best score'],int(s))
        if rng.random()<.02: pool=[]                          # start again
    print(dict(sorted(C.items())),'BAD',dict(bad))
