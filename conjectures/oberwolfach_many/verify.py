"""Finite local checks for the four-table proof. Run with assertions enabled."""
from collections import Counter, defaultdict
from functools import lru_cache

from four import frames, pieces, rules
from rotate import cycles, halves


def check_frame(f):
    m = (f.n-1)//2
    h = m//2
    d = f.t + 4*f.width
    q = h + f.offset
    assert 1 <= f.width <= 3 and f.t >= 3 and d < q < m-d
    limit = f.n - (f.n % 4 == 1)
    assert len(f.ends) % 2 == 0
    count = Counter()
    edges = list(zip(f.ends[::2], f.ends[1::2]))
    for x, y in edges:
        assert 0 <= x < y < limit and x < 2*m
        if y >= 2*m:
            count[3+y-2*m, x//m] += 1
            continue
        i, j = sorted((x % m, y % m))
        delta = j-i
        slope = f.lift(j, 1) - f.lift(i, 1) - delta
        if delta <= f.t:
            assert slope == 0
        elif delta >= m-f.t:
            assert slope == 8
        else:
            assert d < delta < m-d and slope == 4
        if x//m == y//m:
            count[x//m, min(delta, m-delta)] += 1
        else:
            count[2, (y-x) % m] += 1

    for j in range(f.t+1, d+1):
        for key in [(0, j), (1, j), (2, j), (2, m-j)]:
            count[key] += 1
    want = Counter((i, j) for i in range(2) for j in range(1, h+1)
                   if not (f.n % 4 == 2 and j == h))
    want.update((2, j) for j in range(m) if not (f.n % 4 == 0 and j == 0))
    want.update((3+j, i) for j in range(limit-2*m) for i in range(2))
    if f.n % 8 == 5:
        [(kind, j)] = (count-want).elements()
        assert kind == 2
        want[2, j] += 1
        want[2, (j+h) % m] -= 1
        (a, b), (x, y) = [(u, v) for u, v in edges if u < m <= v and (v-u) % m == j]
        assert abs(a-x) == abs(b-y) == h
        assert abs(f.lift(a, 1)-f.lift(x, 1)) == abs(f.lift(b, 1)-f.lift(y, 1)) == h+4
    assert count == want


def check_records(piece):
    records = []
    assert len(piece) == 2
    for paths in piece:
        for path in paths:
            assert len(path) >= 2
            for x, y in zip(path, path[1:]):
                if x % 4 >= 2:
                    x, y = y, x
                assert x % 4 < 2 <= y % 4
                records.append((x % 2, y % 2, x//4 + y//4))
    assert sorted(records) == [(i, j, s) for i in range(2)
                               for j in range(2) for s in range(4)]


def endpoints(paths):
    return [x for path in paths for x in (path[0], path[-1])]


@lru_cache(None)
def check_ports(index, strip, left, right):
    paths = pieces()[index][strip]
    want = Counter({x: 2 for x in range(8)})
    for x in left:
        want[x] += -1 if x >= 0 else 1
    for x in right:
        want[8+x] += 1 if x >= 0 else -1
    ports = list(left) + [8+x for x in right]
    assert len(set(ports)) == len(ports)
    assert sorted(endpoints(paths)) == sorted(ports)
    assert Counter(z for p in paths for a, b in zip(p, p[1:]) for z in (a, b)) == want


@lru_cache(None)
def check_strip(program, strip):
    """Trace the paths, then check each loop preserves each path separately."""
    if len(program) == 2:
        loops = (None, program[-1])
        events = program[:1]
    else:
        loops, events = program[::2], program[1::2]
    ports = []
    for loop in loops:
        if loop is not None:
            ports.append(frozenset(p[0] for p in pieces()[loop][strip]))
        else:
            ports.append(None)
    if ports[0] is None:
        ports[0] = frozenset(endpoints(pieces()[events[0]][strip])) - {8+x for x in ports[1]}
    for i, cut in enumerate(ports):
        assert (len(cut) == 2 and sorted(x//4 for x in cut) == [0, 1] or
                len(cut) == 4 and sorted(x//4 for x in cut) == [-1, 0, 0, 0])
        if loops[i] is not None:
            check_ports(loops[i], strip, cut, cut)

    adj = defaultdict(list)
    for i, event in enumerate(events):
        check_ports(event, strip, ports[i], ports[i+1])
        for path in pieces()[event][strip]:
            for a, b in zip(path, path[1:]):
                adj[8*i+a].append(8*i+b)
                adj[8*i+b].append(8*i+a)
    outer = ports[0]
    inner = {x + 8*len(events) for x in ports[-1]}
    assert outer.isdisjoint(inner)
    assert all(len(ns) == (1 if x in outer | inner else 2) for x, ns in adj.items())
    cap = {}
    for start in outer | inner:
        if start in cap:
            continue
        x = start
        while True:
            cap[x] = start
            rest = [y for y in adj[x] if y not in cap]
            if not rest:
                break
            [x] = rest
        assert x != start and x in outer | inner
    assert len(cap) == len(adj)
    out = []
    for i, loop in enumerate(loops):
        if loop is None:
            continue
        lengths = Counter()
        for path in pieces()[loop][strip]:
            a, b = path[0], path[-1]-8
            assert a in ports[i] and b in ports[i]
            p = cap[8*i+a]
            assert p == cap[8*i+b]
            lengths[p] += len(path)-1
        assert max(Counter(cap[8*i+x] for x in ports[i]).values()) <= 2
        out.append(tuple(lengths.items()))
    return out


# Ordered increments in the coordinates of the *tables*, independently
# of the inverse formulas used by the selector.
GROWTH = {
    0: ((4,4,8,0), (0,8,8,0), (0,0,8,8), (0,0,0,16)),
    1: ((4,4,8,0), (0,8,8,0), (0,8,0,8), (0,0,0,16)),
    2: ((4,4,8,0), (4,4,0,8), (0,8,0,8), (0,0,0,16)),
    3: ((0,0,8,8), (0,0,0,16)),
    4: ((8,8,0,0), (0,0,8,8)),
    5: ((0,8,8,0), (0,0,0,16)),
    6: ((0,8,0,8), (0,0,8,8)),
    7: ((0,0,16,0), (0,0,0,16)),
    9: ((0,0,0,16),),
}


def check_rule(rule):
    f = rule.frame
    assert sum(rule.sizes) == f.n and min(rule.sizes) >= 3
    assert rule.reverse in (0, 1)
    loops, events = rule.slots()
    assert len(events) == f.width and len(loops) == f.width+1
    changes = GROWTH[rule.form]
    assert sum(x is not None for x in loops) == len(changes)
    edges = f.edges(events)
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    contributions = [[] for _ in changes]
    used = set()
    for s in range(2):
        # Distinct strip vertices must not alias, even at a negative
        # initial port which wraps around column zero.
        codes = {z+8*i for i, block in enumerate(events)
                 for path in pieces()[block][s] for z in path}
        for z in codes:
            v = f.vertex(s, z, 0)
            assert v not in used
            used.add(v)
            if z < 0:
                m = (f.n-1)//2
                d = f.t + 4*f.width
                q = m//2 + f.offset
                assert d < v % m < q or q+d < v % m
        paths = check_strip(rule.program, s)
        if len(paths) == 3:
            paths = paths[::2]
        assert len(paths) == len(changes)
        for i, caps in enumerate(reversed(paths) if rule.reverse else paths):
            for x, length in caps:
                contributions[i].append((f.vertex(s, x, 0), length))

    # Column signatures allow equal-size tables. In each half the same
    # permutation must work simultaneously for all the growth slots.
    want = sorted(zip(rule.sizes, *changes))
    bases = halves(f.n, edges) if f.n % 4 == 1 else [cycles(f.n, edges)]
    for tables in bases:
        owner = {x: j for j, table in enumerate(tables) for x in table}
        got = [[len(table)] + [0]*len(changes) for table in tables]
        for i, caps in enumerate(contributions):
            for x, length in caps:
                got[owner[x]][1+i] += length
        assert sorted(map(tuple, got)) == want, (rule, got, want)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for piece in pieces():
        check_records(piece)
    print(len(pieces()), "paired pieces")
    for frame in frames():
        check_frame(frame)
    print(len(frames()), "end graphs")
    total = 0
    for group in rules().values():
        for _, rule in group:
            check_rule(rule)
            total += 1
    print(total, "growth rules")
