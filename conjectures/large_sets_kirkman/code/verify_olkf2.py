"""python3 verify_olkf2.py FILE.json ...: checks OLKF(2^k) from the JSON alone (every triple once, every class, every member)"""
import sys,json,itertools
def verify2(d):
    k=d['k']; n=2*k; mem={}
    from verify_olkf import closure
    for m in d['members']:
        x=m['member']; S=closure(m['S'],n); cl=set()
        for y,T in m['base']:
            c=frozenset(tuple(sorted(g[p] for p in t)) for t in T for g in S if g[2*y]//2==y)
            for g in S: cl.add(frozenset(tuple(sorted(g[p] for p in t)) for t in c))
        miss=[]
        for c in cl:
            u=sorted(p for t in c for p in t); assert len(u)==len(set(u))==2*(k-2); r=set(range(k))-{p//2 for p in u}; assert len(r)==2 and x//2 in r; miss.append((r-{x//2}).pop())
            assert all(len({p//2 for p in t})==3 for t in c)
        assert sorted(miss)==[y for y in range(k) if y!=x//2]
        f=frozenset(cl); assert f not in mem; mem[f]=1; Q=[f]
        for c in Q:
            for g in m['G']:
                u=frozenset(frozenset(tuple(sorted(g[p] for p in t)) for t in a) for a in c)
                if u not in mem: mem[u]=1; Q.append(u)
    assert len(mem)==2*k; al=[t for c in mem for a in c for t in a]; assert len(al)==len(set(al))==8*k*(k-1)*(k-2)//6
    # each member: triples pairwise share at most one point
    for c in mem:
        pr=[q for a in c for t in a for q in itertools.combinations(t,2)]; assert len(pr)==len(set(pr))==2*(k-1)*(k-2)
    return f'OK OLKF(2^{k})'
if __name__=='__main__':
    for f in sys.argv[1:]: print(f,verify2(json.load(open(f))),flush=True)
