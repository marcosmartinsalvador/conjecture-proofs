"""Pay 44 per short table, including its own seats, by pairing expensive passes."""
from functools import lru_cache
import json

from carriers import HERE, assign, families, offer, paths, split_caps


def key(piece):
    return (piece[1]%16 if piece[1] else -1, *sorted(map(len,piece[4:])))


@lru_cache(None)
def pairs():
    with (HERE/'pairs.jsonl').open() as f:
        return {g:{key(p):p for p in L} for g,L in map(json.loads,f)}


def expensive(P,d):
    return P[-1,d][0]==3


def double(P,Q,d,e,i):
    """Two expensive jobs in increasing order, ending in a turn."""
    candidates = []
    p = Q.get((i,d,e))
    if p:
        candidates.append((p[1],[p]))
    for p,last in [(Q[-1,d,e],0),(P[-1,d],e),(P[-1,e],d)]:
        cost = paths(p)
        x,blocks = offer(P,last,(i-cost)%16)
        candidates.append((cost+x,[p]+blocks))
    return min(candidates)


def passes(P,Q,load):
    """Ordinary passes first, followed by pairs and at most one singleton."""
    pending = None
    for d in load:
        if not expensive(P,d):
            yield P[-1,d]
        elif pending is None:
            pending = d
        else:
            yield Q[-1,pending,d]
            pending = None
    if pending is not None:
        yield P[-1,pending]


def pack_pairs(a,sizes):
    g = a['order']
    _,P = families()[g]
    Q = pairs()[g]
    if len(sizes)<2 or sizes[0]>=32:
        return
    jobs = sorted(sizes,key=lambda x:x<32 and expensive(P,x))
    parts = assign(jobs,lambda d:44-d,36)
    if parts is None:
        return
    _,loads = parts
    hosts = [x for x in sizes if x>=32]
    y,b,cap = split_caps()[g]
    straight = a['pieces'][0]
    result = []
    for h,load in zip(hosts[:-1],loads[:-1]):
        if len(load)==2 and expensive(P,load[0]):
            x,blocks = double(P,Q,*load,(h-y)%16)
        else:
            prefix = list(passes(P,Q,load[:-1]))
            result.extend(prefix)
            h -= sum(map(paths,prefix))
            x,blocks = offer(P,load[-1] if load else 0,(h-y)%16)
        assert h>=x+y and (h-x-y)%16==0
        result.extend([straight]*((h-x-y)//16))
        result.extend(blocks)
        y = paths(blocks[-1])-blocks[-1][1]
    tail = list(passes(P,Q,loads[-1]))
    rest = hosts[-1]-sum(map(paths,tail))-b-y
    assert rest>=0 and rest%16==0
    return dict(a,**cap), result+tail+[straight]*(rest//16)
