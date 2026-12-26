"""Independent check of OLKF(6^k). File: points 6k, group of point p = p//6. G: permutations. members: group x, S: permutations, base: [[y, triples]].
A member = the smallest S-invariant family of classes such that for each listed y one class misses the groups x and y and contains the listed triples;
classes are built as: orbit of the listed triples under the subgroup of S that maps the partial class into a disjoint-or-equal position (found by union of the stabiliser)."""
import sys, json, itertools
def closure(gens,n):
    I=tuple(range(n)); S={I}; Q=[I]
    for a in Q:
        for g in gens:
            b=tuple([g[i] for i in a])
            if b not in S: S.add(b); Q.append(b)
    return Q
def verify(fn):
    d=json.load(open(fn)); k=d['k']; n=6*k; members={}
    for m in d['members']:
        x=m['group']; S=closure(m['S'],n); classes=set()
        for y,T in m['base']:
            need=2*(k-2); T=[tuple(t) for t in T]
            # S-elements fixing group y; those are split in 3 cosets by the class; the kernel is the set of g with g(T) inside one parallel class
            Sy=[g for g in S if g[6*y]//6==y]
            if len(T)==need: cl=frozenset(T)
            else:
                cl=None; c=need/len(T)
                # grow: the kernel has index 3 in Sy; try the index-3 subgroups
                for K in index3(Sy):
                    u=set(tuple(sorted(g[p] for p in t)) for t in T for g in K)
                    if len(u)==need and len({p for t in u for p in t})==3*need: cl=frozenset(u); break
                assert cl is not None,(x,y)
            for g in S: classes.add(frozenset(tuple(sorted((g[a],g[b],g[c]))) for a,b,c in cl))
        cnt={}
        for c in classes:
            pts=[p for t in c for p in t]; assert len(pts)==len(set(pts))==6*(k-2)
            miss=set(range(k))-{p//6 for p in pts}; assert len(miss)==2 and x in miss
            y=(miss-{x}).pop(); cnt[y]=cnt.get(y,0)+1
            for t in c: assert len({p//6 for p in t})==3
        assert all(cnt.get(y)==3 for y in range(k) if y!=x),cnt
        tr=[t for c in classes for t in c]; assert len(tr)==len(set(tr))==6*(k-1)*(k-2)
        # every pair of points from different groups other than x exactly once: count + distinctness
        pr=set(q for t in tr for q in itertools.combinations(t,2)); assert len(pr)==3*len(tr)==36*(k-1)*(k-2)//2
        f=frozenset(tr); assert f not in members; members[f]=x; Q=[(f,x)]
        for tr,x in Q:
            for g in m['G']:
                u=frozenset(tuple(sorted((g[a],g[b],g[c]))) for a,b,c in tr)
                if u not in members: members[u]=g[6*x]//6; Q.append((u,members[u]))
                else: assert members[u]==g[6*x]//6
        for g in m['G']+m['S']: assert all(g[p]//6==g[6*(p//6)]//6 for p in range(n)) and sorted(g)==list(range(n))
    allt=set(); tot=0
    for tr in members: tot+=len(tr); allt|=tr
    assert len(members)==6*k and tot==len(allt)==216*k*(k-1)*(k-2)//6
    return f'OK OLKF(6^{k}): {len(members)} members, {tot} triples'
def index3(L):
    """subgroups of index 3 (normal, kernel of a map to Z3) of the group given as list"""
    n=len(L[0]); I=tuple(range(n)); mul=lambda a,b:tuple([a[i] for i in b]); m=len(L)//3
    # normal index-3 subgroup contains all cubes and commutators
    base=set(); 
    gens=[mul(a,mul(a,a)) for a in L]
    inv={a:None for a in L}
    for a in L:
        b=[0]*n
        for i,v in enumerate(a): b[v]=i
        inv[a]=tuple(b)
    sm=L if len(L)<40 else L[:40]
    gens+= [mul(mul(a,b),mul(inv[a],inv[b])) for a in sm for b in sm]
    N=closure(list(set(gens)),n); out=[]; seen=set()
    if len(N)==m: return [N]
    for a in L:
        for K0 in ([a],):
            K=closure(list(N)[:]+K0 if len(N)<60 else list(N)+K0,n)
            f=frozenset(K)
            if len(K)==m and f not in seen: seen.add(f); out.append(K)
            if len(K)*3==m: # need one more generator
                for b in L:
                    K2=closure(K+[b],n); f=frozenset(K2)
                    if len(K2)==m and f not in seen: seen.add(f); out.append(K2)
    return out
if __name__=='__main__':
    for f in sys.argv[1:]: print(f,verify(f))
