#!/usr/bin/env python3
"""Independent rotation-system checker, implementation 1 (pure Python, dict-based dart tracing).

Written from a specification only; shares no code with the generator (rotations.py, verify.py) or with check_c.c.

Usage as a module:  check(rot, adj)  where adj is a dict v -> set of required neighbours.
Graph builders: tripartite(l, m, n) and bipartite_plus(a, b, extra_edges).
CLI:  check_py.py FILE tri L M N        (FILE holds one JSON rotation system)
      check_py.py FILE bip A B [u-v ...]
Prints one JSON line with the result.
"""
import json
import sys
from collections import Counter


def tripartite(l, m, n):
    """Vertices 0..m-1 = B, m..m+n-1 = C, m+n..V-1 = A. Returns (V, part-of-vertex, adjacency)."""
    V = l + m + n
    part = {}
    for v in range(V):
        part[v] = 'B' if v < m else ('C' if v < m + n else 'A')
    adj = {v: {u for u in range(V) if part[u] != part[v]} for v in range(V)}
    return V, adj


def bipartite_plus(a, b, extra):
    """Vertices 0..a-1 vs a..a+b-1, complete bipartite, plus listed extra edges."""
    V = a + b
    adj = {v: set() for v in range(V)}
    for x in range(a):
        for y in range(a, V):
            adj[x].add(y)
            adj[y].add(x)
    for (x, y) in extra:
        assert y not in adj[x] and x != y, "extra edge duplicates an existing edge"
        adj[x].add(y)
        adj[y].add(x)
    return V, adj


def trace_faces(rot, direction):
    """direction=+1: next dart after (u,v) is (v, entry right after u in rot[v]);
    direction=-1: right before. Returns list of face lengths."""
    nxt = {}
    for v, lst in enumerate(rot):
        k = len(lst)
        for i, u in enumerate(lst):
            nxt[(v, u)] = lst[(i + direction) % k]  # neighbour of v following u
    darts = [(u, v) for v, lst in enumerate(rot) for u in lst]  # dart (u,v) for each u in rot[v]
    seen = set()
    lengths = []
    for d in darts:
        if d in seen:
            continue
        L = 0
        cur = d
        while cur not in seen:
            seen.add(cur)
            u, v = cur
            w = nxt[(v, u)]
            cur = (v, w)
            L += 1
        if cur != d:
            raise AssertionError("dart map is not a permutation")
        lengths.append(L)
    assert len(seen) == len(darts)
    return lengths


def check(rot, V, adj, g_expected=None):
    res = {'ok': True, 'errors': []}

    def err(s):
        res['ok'] = False
        res['errors'].append(s)

    if not isinstance(rot, list) or len(rot) != V:
        err("rot has wrong length %r (expected V=%d)" % (len(rot) if isinstance(rot, list) else None, V))
        return res
    for v in range(V):
        lst = rot[v]
        if not all(isinstance(x, int) and not isinstance(x, bool) for x in lst):
            err("rot[%d] has non-integer entry" % v)
            continue
        if len(set(lst)) != len(lst):
            err("rot[%d] has repeated entry" % v)
        if set(lst) != adj[v]:
            err("rot[%d] neighbour set wrong: missing %s extra %s" %
                (v, sorted(adj[v] - set(lst))[:5], sorted(set(lst) - adj[v])[:5]))
    if not res['ok']:
        return res
    E2 = sum(len(adj[v]) for v in range(V))
    assert E2 % 2 == 0
    E = E2 // 2
    fa = trace_faces(rot, +1)
    fb = trace_faces(rot, -1)
    res.update(V=V, E=E, F=len(fa), F_before=len(fb),
               hist=dict(sorted(Counter(fa).items())),
               hist_before=dict(sorted(Counter(fb).items())))
    if len(fa) != len(fb) or Counter(fa) != Counter(fb):
        err("after/before face tracing disagree")
    chi = V - E + len(fa)
    res['chi'] = chi
    if chi % 2:
        err("odd Euler characteristic")
    res['genus'] = (2 - chi) // 2
    if g_expected is not None:
        res['g_expected'] = g_expected
        if chi != 2 - 2 * g_expected:
            err("V-E+F=%d but 2-2g=%d" % (chi, 2 - 2 * g_expected))
    return res


def g_target(l, m, n):
    x = (l - 2) * (m + n - 2)
    return -((-x) // 4)  # exact integer ceiling


def main(argv):
    rot = json.load(open(argv[1]))
    mode = argv[2]
    if mode == 'tri':
        l, m, n = map(int, argv[3:6])
        V, adj = tripartite(l, m, n)
        r = check(rot, V, adj, g_target(l, m, n))
        r['E_formula'] = l * (m + n) + m * n
        if r.get('E') is not None and r['E'] != r['E_formula']:
            r['ok'] = False
            r['errors'].append('E mismatch with formula')
    else:
        a, b = int(argv[3]), int(argv[4])
        extra = [tuple(map(int, s.split('-'))) for s in argv[5:]]
        V, adj = bipartite_plus(a, b, extra)
        r = check(rot, V, adj, None)
    print(json.dumps(r))


if __name__ == '__main__':
    main(sys.argv)
