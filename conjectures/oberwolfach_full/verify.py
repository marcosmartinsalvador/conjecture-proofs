"""Finite certificate checks for the construction in PROOF.md. No search."""
from collections import Counter
import json
from pathlib import Path
from layout import P, R
from inventory import complete


def normal(c, s, v, b):
    # s*T + v*start + b, modulo 8*T+c
    q, s = divmod(s, 8)
    return s, v, b-q*c


def diff(c, x, y):
    """Undirected pure difference or mixed difference from row 0 to row 1."""
    r, s, v, b = x
    a, t, u, d = y
    if r != a:
        if r:
            return diff(c, y, x)
        return 2, normal(c, t-s, u-v, d-b)
    return r, min(normal(c, t-s, u-v, d-b), normal(c, s-t, v-u, b-d))


def position(z, i, j):
    s, v = P[i]
    return int(i >= 4), s, v, z['shift'][i]+(j if v > 0 else -j)


def record(k, p, a):
    r, s, v = R[k]
    return r, s+p*v, v*(1-2*p), a


def piece(z, c, w, x, path, other, *cycles):
    assert w > 0
    slots = [(i,j) for i,(_,v) in enumerate(P) for j in range(abs(v)*w)]
    left = [slots.index(tuple(t)) for t in z['port']]
    right = [len(slots), len(slots)+1]
    slots += [(i,j+w*abs(P[i][1])) for i,j in z['port']]
    assert all(len(p)>=3 for p in cycles)
    assert sorted(path+other+sum(cycles,[])) == list(range(16*w+2))
    assert min(len(path),len(other)) >= 2
    assert path[0] == left[0]
    if x:
        assert path[-1] == left[1] and [other[0],other[-1]] == right
        assert len(path) == x+1
    else:
        assert other[0] == left[1] and sorted([path[-1],other[-1]]) == right
    vertices = [position(z, *t) for t in slots]
    actual = Counter(diff(c, vertices[i], vertices[j]) for p in (path,other)
                     for i,j in zip(p,p[1:]))
    for p in cycles:
        actual.update(diff(c,vertices[i],vertices[j]) for i,j in zip(p,p[1:]+p[:1]))
    want = Counter()
    for rec in z['records']:
        r, s, v, b = record(*rec)
        for t in range(w):
            target = normal(c,s,v,b+t*v)
            if r < 2:
                target = min(target,normal(c,-s,-v,-b-t*v))
            want[r,target] += 1
    assert actual == want


def cap_paths(z, switched=False, split=False, subdivide=None, isolated=()):
    edges = z['edges']
    if switched:
        (a,b),(x,y) = edges[:2]
        edges = [[a,y],[x,b]] + edges[2:]
    adj = [[] for _ in z['cap']]
    for i,j in edges:
        assert 0 <= i < j or 0 <= j < i
        adj[i].append(j)
        adj[j].append(i)
    seen = set(isolated)
    assert len(seen)==len(isolated) and all(4<=i<len(adj) for i in seen)
    assert all(len(v) == (0 if i in seen else 1 if i < 4 else 2) for i,v in enumerate(adj))
    lengths = []
    for start in ((0,2) if split else (0,1)):
        u = start
        length = 0
        assert u not in seen
        while u not in seen:
            seen.add(u)
            rest = [v for v in adj[u] if v not in seen]
            if not rest:
                break
            v = rest[0]
            length += 1
            if subdivide is not None:
                (r,s,b),(p,t,e) = z['cap'][u],z['cap'][v]
                c = (z['order']-1)//2
                if r==p==subdivide and normal(c,t-s,0,e-b)==(4,0,c//2):
                    length += 1
            u = v
        assert u in ((start+1,) if split else (2,3))
        lengths.append(length)
    assert len(seen) == len(adj)
    return lengths


def inventory(z, g, split=False, isolated=()):
    c = (g-1)//2
    lo, hi = z['lo'], z['hi']
    assert min(lo,hi) >= 0
    assert len(z['port']) == 2 and z['port'][0] != z['port'][1]
    for i,j in z['port']:
        assert 0 <= i < len(P) and 0 <= j < abs(P[i][1])
    cap = z['cap']
    assert all(r in (0,1,2) for r,s,b in cap)
    fixed = [] if g%4 == 1 else list(range(g-2*c))
    assert sorted((s,b) for r,s,b in cap if r == 2) == [(0,d) for d in fixed]
    for q,(u,d) in enumerate([(0,lo),(1,-hi)]):
        for j,t in enumerate(z['port']):
            r,s,v,b = position(z,*t)
            a,f,h = cap[2*q+j]
            assert a == r and normal(c,s+u*v-f,0,b+d*v-h) == (0,0,0)
    cap_paths(z,split=split,isolated=isolated)
    edges = z['edges'][:]
    if isolated:
        assert split and g in (7,8) and len(isolated)==23
        edges.extend(zip(isolated,isolated[1:]+isolated[:1]))
    if g%8 == 5:
        (a,b),(x,y) = edges[:2]
        for j,(i,k) in enumerate([(a,x),(b,y)]):
            r,s,d = cap[i]
            p,t,e = cap[k]
            assert p == r == j
            assert normal(c,t-s,0,e-d) == (4,0,c//2)
        edges[1] = [a,y]   # account for the missing mixed class
        cap_paths(z,True,split)

    # Five residue inventories. An entry is (start slope, constant, step).
    # All nonconstant progressions have length T-lo-hi.
    groups = [[] for _ in range(5)]
    for i,(_,v) in enumerate(P):
        for j in range(abs(v)):
            r,s,v,b = position(z,i,j)
            groups[r].append((s,b+lo*v,v))
    for r,s,b in cap[2:]:
        if r < 2:
            groups[r].append((s,b,0))
    for a in groups[2:4]:
        a.append((0,0,0))
        if c%2 == 0:
            a.append((4,c//2,0))
    if g%4 == 0:
        groups[4].append((0,0,0))

    def add(r,s,b,v):
        groups[2+r].append((s,b,v))
        if r < 2:
            groups[2+r].append((-s,-b,-v))

    for rec in z['records']:
        r,s,v,b = record(*rec)
        add(r,s,b+v*lo,v)
    antipodes = []
    incidences = []
    for i,j in edges:
        (r,s,b),(p,t,e) = sorted([cap[i],cap[j]])
        if p == 2:
            assert r < 2
            incidences.append((e,r))
        elif r == p and c%2 == 0 and normal(c,t-s,0,e-b) == (4,0,c//2):
            antipodes.append(r)
        else:
            add(r if r == p else 2,t-s,e-b,0)
    assert sorted(antipodes) == ([0,1] if g%4 == 1 else [])
    assert sorted(incidences) == [(d,r) for d in fixed for r in (0,1)]

    for group in groups:
        complete(group,8,c,lo+hi,12)


def placement(z, g, lower, largest):
    assert z['pieces'][0][:2] == [1,0]
    turns = {x%16:(x,16*w-x) for w,x,*_ in z['pieces'] if x}
    assert sorted(turns) == list(range(16))
    for i,(_,b) in turns.items():
        for j,(a,_) in turns.items():
            assert b+a <= lower+(j-i-lower)%16
    cost = g+16*(z['lo']+z['hi'])
    for size in range(largest, largest+16):
        assert any(cost+a+turns[(i+g-size)%16][1] <= size
                   for i,(a,_) in turns.items())


def read(name):
    with Path(__file__).with_name(name+'.jsonl').open() as f:
        return list(map(json.loads,f))


def verify():
    count = 0
    for name,largest in [('patterns',49),('supplement',57)]:
        rows = read(name)
        assert [z['order'] for z in rows] == list(range(1,17))
        for z in rows:
            g = z['order']
            inventory(z,g)
            for p in z['pieces']:
                piece(z,(g-1)//2,*p)
                count += 1
            placement(z,g,32,largest)

    seen = []
    for g,w,x,p,q,cycle in read('small'):
        assert x == 0 and w <= 3 and 16*w-len(cycle) <= 29
        piece(rows[g-1], (g-1)//2,w,x,p,q,cycle)
        count += 1
        seen.append((g,len(cycle)))
    assert sorted(seen) == [(g,l) for g in range(1,17) for l in range(3,32)]
    print(f'Checked all 16 residues in both families and {count} pieces.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
