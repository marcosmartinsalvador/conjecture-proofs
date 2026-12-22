"""Packing with a short cycle inside the turn at the end of a gap."""
from functools import lru_cache
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


@lru_cache(None)
def families():
    with (HERE/'carriers.jsonl').open() as f:
        return {g:(b, index(pieces)) for g,b,pieces in map(json.loads,f)}


def index(pieces):
    # The key -1 means a pass, 0..15 means the prefix residue of a turn.
    return {(x%16 if x else -1, len(z[0]) if z else 0):piece
            for piece in pieces for w,x,p,q,*z in [piece]}


def paths(piece):
    return len(piece[2])+len(piece[3])-2


def offer(pieces, d, residue):
    """The shortest prefix using a single turn, optionally preceded by a pass."""
    candidates = []
    p = pieces.get((residue,d))
    if p is not None:
        candidates.append((p[1],[p]))
    if d:
        a = pieces[-1,d]
        b = pieces[(residue-paths(a))%16,0]
        candidates.append((paths(a)+b[1],[a,b]))
    return min(candidates)


def assign(sizes,debit,reserve):
    hosts = [x for x in sizes if x>=32]
    jobs = [x for x in sizes if x<32]
    if not hosts or hosts[-1]<reserve:
        return
    loads = [[] for _ in hosts]
    # The last job in a non-end gap can be carried by a turn.
    # Earlier jobs in that gap travel in separate passes.
    for d in jobs:
        for i,v in enumerate(hosts):
            if i==len(hosts)-1:
                if v-debit(d) < reserve:
                    return
            elif v<45:
                continue
            loads[i].append(d)
            hosts[i] -= debit(d)
            break

    return hosts,loads


def gaps(hosts,loads,pieces,straight,y):
    result = []
    for host,load in zip(hosts[:-1],loads[:-1]):
        d = load[-1] if load else 0
        if d:
            host += paths(pieces[-1,d])
        result.extend(pieces[-1,k] for k in load[:-1])
        x,blocks = offer(pieces,d,(host-y)%16)
        assert x+y<=host and (host-x-y)%16==0
        result.extend([straight]*((host-x-y)//16))
        result.extend(blocks)
        y = paths(blocks[-1])-blocks[-1][1]
    result.extend(pieces[-1,k] for k in loads[-1])
    return result,y


def pack(a, sizes):
    g = a['order']
    B,pieces = families()[g]
    parts = assign(sizes,lambda d:paths(pieces[-1,d]),49)
    if parts is None:
        return
    hosts,loads = parts
    C = g+16*(a['lo']+a['hi'])
    last = hosts[-1]
    straight = a['pieces'][0]
    for i in range(16):
        first = pieces[i,0]
        if C+first[1]+B-(B+first[1]+C-last)%16 > last:
            continue
        y = paths(first)-first[1]
        result,y = gaps(hosts,loads,pieces,straight,y)
        rest = last-C-first[1]-y
        assert rest>=0 and rest%16==0
        return a,[first]+result+[straight]*(rest//16)


@lru_cache(None)
def split_caps():
    with (HERE/'split.jsonl').open() as f:
        return {g:(x,y,dict(lo=l,hi=h,cap=c,edges=e))
                for g,x,y,l,h,c,e in map(json.loads,f)}


def pack_split(a,sizes):
    """Use one end path per outer gap. This includes zero turns with a single host."""
    g = a['order']
    _,pieces = families()[g]
    parts = assign(sizes,lambda d:paths(pieces[-1,d]),32)
    if parts is None or len(sizes)<2:
        return
    hosts,loads = parts
    x,b,cap = split_caps()[g]
    straight = a['pieces'][0]
    result,y = gaps(hosts,loads,pieces,straight,x)
    rest = hosts[-1]-b-y
    assert rest>=0 and rest%16==0
    return dict(a,**cap),result+[straight]*(rest//16)


@lru_cache(None)
def special():
    with (HERE/'uniform48.json').open() as f:
        return json.load(f)


def boundary(sizes):
    """Cases at equality with one host, or all tables of size 48."""
    if sum(sizes)!=48*len(sizes):
        return
    a = special()
    passes = {len(p[4]):p for p in a['pieces'] if len(p)==5}
    unit = next(p for p in a['pieces'] if not p[1] and p[0]==1)
    turn = next(p for p in a['pieces'] if p[1])
    if min(sizes)==48:
        return a,[turn]+([unit]*2+[turn])*(len(sizes)-1)
    if sum(x>=32 for x in sizes)==1:
        result = [turn]+[passes[x] for x in sizes if x<32]
        return a,result+[unit]*(3*len(sizes)-2-sum(p[0] for p in result))
