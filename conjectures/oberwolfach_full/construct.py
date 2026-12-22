"""Generate dinners by joining turns at the prescribed distances."""
import json
from pathlib import Path
import sys
from functools import lru_cache

from layout import P
from paired import pack_pairs
from windows import pack_window, leftovers
from carriers import boundary, pack, pack_split

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "oberwolfach_three"))
from rotate import develop


@lru_cache(None)
def data(name='patterns'):
    with (HERE / f'{name}.jsonl').open() as f:
        return {a['order']:a for a in map(json.loads,f)}


@lru_cache(None)
def small():
    with (HERE / 'small.jsonl').open() as f:
        return {(g,len(p[-1])):p for g,*p in map(json.loads,f)}


def parameters(a, n):
    assert (n-a['order']) % 16 == 0
    return (n-a['order'])//16, (n-1)//2


def fixed(v, T, m):
    row, s, b = v
    if row < 2:
        return row*m+(s*T+b)%m
    return 2*m+b


def slot(a, i, z, T, m):
    s, v = P[i]
    return (i>=4)*m+(s*T+a['shift'][i]+(z if v>0 else -z))%m


def indices(a, w):
    return [(i,z) for i,(_,v) in enumerate(P) for z in range(w*abs(v))]+[
        (i,z+abs(P[i][1])*w) for i,z in a['port']]


def programs(a, lengths, n):
    """Try every offset of the first turn and all nonoverlapping blocks."""
    T, _ = parameters(a,n)
    steps = T-a['lo']-a['hi']
    if steps < 1:
        return
    straight = a['pieces'][0]
    assert straight[0:2] == [1,0]
    marks = [0]
    for x in lengths[:-1]:
        marks.append(marks[-1]+x)
    startmax = 16*steps-marks[-1]
    for start in range(min(startmax, max(p[1] for p in a['pieces'])),0,-1):
        script = []
        end = 0
        for d in marks:
            d += start
            choices = [(16*w-x, j) for j,(w,x,*_) in enumerate(a['pieces'])
                       if x and d%16==x%16 and d-x>=end]
            if not choices:
                break
            extra,j = min(choices)
            p = a['pieces'][j]
            script.extend([straight]*((d-p[1]-end)//16))
            script.append(p)
            end = d+extra
        else:
            if end <= 16*steps:
                yield script+[straight]*(steps-end//16)


def edges(a, n, script):
    T,m = parameters(a,n)
    vs = [fixed(v,T,m) for v in a['cap']]
    result = [(vs[x],vs[y]) for x,y in a['edges']]
    b = a['lo']
    for w, turn, p, q, *cycles in script:
        vs = [slot(a,i,z+abs(P[i][1])*b,T,m) for i,z in indices(a,w)]
        for path in (p,q):
            result.extend((vs[x],vs[y]) for x,y in zip(path,path[1:]))
        for cycle in cycles:
            result.extend((vs[x],vs[y]) for x,y in zip(cycle,cycle[1:]+cycle[:1]))
        b += w
    assert b == T-a['hi']
    return result


def allocate(a, sizes):
    """Deduct the path lengths of the extra pieces from their host tables."""
    g = a['order']
    hosts = [x for x in sizes if x >= 32]
    if not hosts:
        return
    loads = [[] for _ in hosts]
    jobs = []
    for x in sizes:
        if x < 32:
            p = small()[g,x]
            jobs.append((16*p[0]-x,p))
    for cost,p in sorted(jobs, reverse=True):
        for j,h in enumerate(hosts):
            if h-cost >= (57 if j == len(hosts)-1 else 32):
                hosts[j] -= cost
                loads[j].append(p)
                break
        else:
            return
    return hosts, loads


def plan(lengths):
    assert lengths and min(lengths)>=3
    n = sum(lengths)
    g = (n-1)%16+1
    sizes = sorted(lengths)
    z = data()[g]
    special = (pack_window(g,sizes) or pack_pairs(z,sizes) or pack_split(z,sizes) or
               boundary(sizes) or pack(z,sizes))
    if special is not None:
        return special
    a = data('supplement' if min(lengths)<32 else 'patterns')[g]
    parts = allocate(a, sorted(lengths))
    if parts is not None:
        hosts,loads = parts
        program = next(programs(a,hosts,sum(hosts)),None)
        if program is not None:
            script = []
            j = 0
            for p in program:
                script.append(p)
                if p[1]:
                    script.extend(loads[j])
                    j += 1
            assert j == len(hosts)
            return a,script
    raise ValueError(f'No placement from this construction for {lengths}')


def base(lengths):
    key = tuple(sorted(lengths))
    if key in leftovers():
        return leftovers()[key]
    a,script = plan(lengths)
    return edges(a,sum(lengths),script)


def walecki(n):
    assert n>=3
    zigzag = [j//2 if j%2==0 else -(j+1)//2 for j in range(n-1)]
    for i in range((n-1)//2):
        yield [[n-1]+[(x+i)%(n-1) for x in zigzag]]


def schedule(lengths):
    if len(lengths)==1:
        return walecki(lengths[0])
    return develop(sum(lengths),base(lengths))


if __name__ == '__main__':
    for night in schedule(list(map(int,sys.argv[1:]))):
        print(json.dumps(night))
