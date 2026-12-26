"""Independent check of RPCS(6^n:3). Points 0..6n+2, group of p<6n is p//6, stem = last three points. File: G (generators), members: group (-1: frame), S (generators), base (full classes).
Checked: the images of the members under G are exactly 6n+1 families of classes; every triple that is not inside a group + stem lies in exactly one of them, exactly once; six members for every group g
(3n-3 classes that cover all points, 4 that cover all points outside g + stem; every pair not inside g + stem exactly once), one frame (3 classes for every group y, covering all points outside y + stem)."""
import sys,json,itertools
from collections import Counter
def closure(gens,N):
    I=tuple(range(N)); S={I}; Q=[I]
    for a in Q:
        for g in gens:
            b=tuple([g[i] for i in a])
            if b not in S: S.add(b); Q.append(b)
    return Q
def verify(fn):
    d=json.load(open(fn)); n=d['n']; N=6*n+3; G=closure(d['G'],N); stem=set(range(6*n,N)); allp=set(range(N))
    for g in d['G']:
        assert sorted(g)==list(range(N)) and {g[s] for s in stem}==stem
        for c in range(n): assert len({g[6*c+i]//6 for i in range(6)})==1
    fam={}
    for m in d['members']:
        S=closure(m['S'],N); cl=set()
        for c in m['base']:
            for g in S: cl.add(frozenset(tuple(sorted((g[a],g[b],g[e]))) for a,b,e in c))
        miss=Counter()
        for c in cl:
            pts=[p for t in c for p in t]; assert len(set(pts))==len(pts); miss[frozenset(allp-set(pts))]+=1
        x=m['group']; grp=lambda y: frozenset(range(6*y,6*y+6))|frozenset(stem)
        if x>=0: assert miss==Counter({frozenset():3*n-3,grp(x):4})
        else: assert miss==Counter({grp(y):3 for y in range(n)})
        T=[t for c in cl for t in c]; pr=[q for t in T for q in itertools.combinations(t,2)]; assert len(pr)==len(set(pr))
        if x>=0: assert set(pr)=={q for q in itertools.combinations(range(N),2) if not set(q)<=grp(x)}
        else: assert set(pr)=={q for q in itertools.combinations(range(6*n),2) if q[0]//6!=q[1]//6}
        tr=frozenset(T)
        for g in G:
            f=frozenset(tuple(sorted((g[a],g[b],g[e]))) for a,b,e in tr); y=g[6*x]//6 if x>=0 else -1
            assert fam.setdefault(f,y)==y
    assert Counter(fam.values())==Counter({**{y:6 for y in range(n)},-1:1})
    cnt=Counter(t for f in fam for t in f); assert max(cnt.values())==1
    want=sum(1 for t in itertools.combinations(range(N),3) if len({p//6 for p in t}-{n})>=2); assert len(cnt)==want and all(len({p//6 for p in t}-{n})>=2 for t in cnt)
    print('OK RPCS(6^%d:3)'%n,'|G|',len(G),'members',len(fam),'triples',len(cnt)); return True
if __name__=='__main__':
    for f in sys.argv[1:]: verify(f)
