"""random line forms that grow deep: new points prefer the faces and the neighbours that were made last (staircases, rings, towers)"""
import random,sys,time,collections
from full3 import whole
def rand_deep(m,n,rng,dang,rec,facebias):
    c=[0]+[rng.choice([0,0,1,1,2]) for _ in range(m)];f=[m]*(m+1);st=[];clos=[[] for _ in range(m+1)]
    for x in range(1,m+1):
        st.append(x)
        for _ in range(c[x]):
            if st: e=st.pop();f[e]=x;clos[x].append(e)
    clos[m]+=st[::-1];G=dict(m=m,f=f,clos=clos,out={x:[] for x in range(1,m+1)},edges=[])
    F=[(list(range(1,m+1)),[('L',x) for x in range(1,m)]+[('I',0)],0)];birth={x:0 for x in range(1,m+1)}
    for it in range(1,n+1):
        w=[(len(b)**.5)*facebias**(t-it) for b,d,t in F];i=rng.choices(range(len(F)),w)[0];b,d,_=F[i];s=len(b)
        k=1 if rng.random()<dang else min(s,rng.choice([2,2,2,3,4]));idx=list(range(s));p=[]
        while len(p)<k:
            q=rng.choices(idx,[rec**(birth[b[j]]-it) for j in idx])[0];idx.remove(q);p.append(q)
        p.sort()
        v=m+len(G['out'])-m+1;G['out'][v]=[b[q] for q in p];ne=[];birth[v]=it
        for q in p: G['edges'].append((v,b[q]));ne.append(('E',len(G['edges'])-1))
        outer=(b[:p[0]+1]+[v]+b[p[-1]:],d[:p[0]]+[ne[0],ne[-1]]+d[p[-1]:],it)
        for j in range(len(p)-1): F.append((b[p[j]:p[j+1]+1]+[v],d[p[j]:p[j+1]]+[ne[j+1],ne[j]],it))
        F[i]=outer
    G['F']=[(b,d) for b,d,_ in F];G['N']=len(G['out']);return G
if __name__=='__main__':
    T=float(sys.argv[1]);rng=random.Random(int(sys.argv[2]));C=collections.Counter();bad=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        G=rand_deep(rng.randint(3,12),rng.randint(6,40),rng,rng.choice([.05,.2,.4]),rng.choice([1,1.3,2,4]),rng.choice([1,1.2,2,5]));C['maps']+=1
        try: whole(G,C)
        except AssertionError as e:
            bad[str(e)[:60]]+=1
            if sum(bad.values())<=2: print('BAD',e,G['out'],G['f'],'m',G['m'])
    print(dict(sorted(C.items(),key=str)),'BAD',dict(bad))
