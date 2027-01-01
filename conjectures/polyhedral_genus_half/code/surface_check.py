"""Build the surface with 12m vertices, exactly as in PROOF.md, and test it with whole numbers.

usage: python3 surface_check.py m        (m = 2: a few seconds; m = 3: about a minute)
"""
import sys, itertools
from collections import defaultdict

m = int(sys.argv[1]) if len(sys.argv) > 1 else 2
n = 4 * m


def triangles():
    T = []
    for i, j, l in itertools.product(range(n), repeat=3):
        s = i + j + l
        if (s in (6 * m - 1, 6 * m) and (j < l or j >= l + 3)) \
                or (j == l + 1 and i + 2 * l in (6 * m - 3, 6 * m)) \
                or (j == l and i + j in (2 * m, 6 * m)):
            T.append((("A", i), ("X", j), ("Y", l)))
    for p, j, l in itertools.product(range(n), repeat=3):
        if j < l and j + l in (2 * m, 6 * m) and p in (j, l):
            T.append((("X", p), ("Y", j), ("Y", l)))
        if j + 1 == l and l in (m, 3 * m) and p in (l, l + 1):
            T.append((("X", p), ("Y", j), ("Y", l)))
    return T


T = triangles()
V = sorted({v for t in T for v in t})
E = defaultdict(list)
link = defaultdict(lambda: defaultdict(list))
for t in T:
    for k in range(3):
        a, b, c = t[k], t[(k + 1) % 3], t[(k + 2) % 3]
        E[frozenset((a, b))].append(t)
        link[a][b].append(c)
        link[a][c].append(b)
assert len(set(map(frozenset, T))) == len(T)
assert all(len(x) == 2 for x in E.values()), "an edge is not in two triangles"
for v, adj in link.items():
    assert all(len(x) == 2 for x in adj.values())
    start = next(iter(adj)); prev, cur, c = None, start, 0
    while True:
        nxt = adj[cur][0] if adj[cur][0] != prev else adj[cur][1]
        prev, cur, c = cur, nxt, c + 1
        if cur == start:
            break
    assert c == len(adj), "the triangles around a vertex form more than one ring"

# directions: neighbours run through their common edge in opposite directions
direction = {T[0]: T[0]}
todo = [T[0]]
while todo:
    t = todo.pop()
    d = direction[t]
    for k in range(3):
        a, b = d[k], d[(k + 1) % 3]
        for u in E[frozenset((a, b))]:
            if u == t:
                continue
            c = next(x for x in u if x not in (a, b))
            if u not in direction:
                direction[u] = (b, a, c)
                todo.append(u)
            f = direction[u]
            assert (b, a) in ((f[0], f[1]), (f[1], f[2]), (f[2], f[0])), "not orientable"
assert len(direction) == len(T), "not connected"
chi = len(V) - len(E) + len(T)
genus = (2 - chi) // 2
print(f"m={m}: {len(V)} vertices, {len(E)} edges, {len(T)} triangles, genus {genus}")
assert len(V) == 12 * m and genus == 6 * m * (m - 1) + 1

# the points
L = 8 * (14 * m + 1)
q = 24 * L + 1


def number(v):
    return 8 * v[1] + 4 if v[0] == "A" else 8 * (4 * m + v[1]) + (3 if v[0] == "X" else 5)


P = {}
for v in V:
    x = number(v)
    P[v] = (q ** (2 * L - x) + q ** (2 * x), q ** (L + x) + q ** (2 * L - 2 * x), x)


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def sign(a, b, c, d):
    u, v, w = sub(P[b], P[a]), sub(P[c], P[a]), sub(P[d], P[a])
    s = (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
         + u[2] * (v[0] * w[1] - v[1] * w[0]))
    assert s != 0, "four corners in one plane"
    return 1 if s > 0 else -1


crossings = 0
for a, b, c in T:
    side = {v: sign(a, b, c, v) for v in V if v not in (a, b, c)}
    for e in E:
        x, y = tuple(e)
        if x in (a, b, c) or y in (a, b, c) or side[x] == side[y]:
            continue
        if sign(x, y, a, b) == sign(x, y, b, c) == sign(x, y, c, a):
            crossings += 1
print("crossings of an edge and a triangle:", crossings)
assert crossings == 0
