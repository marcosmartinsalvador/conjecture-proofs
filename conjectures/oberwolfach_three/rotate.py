"""Develop a labelled 2-factor. Seats are numbered 0 through n-1."""


def cycles(n, edges):
    """Read an undirected 2-factor as a list of cyclic orders."""
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    assert all(len(ns) == 2 for ns in adj)
    seen = set()
    result = []
    for x in range(n):
        if x in seen:
            continue
        path = []
        prev, cur = None, x
        while cur not in seen:
            seen.add(cur)
            path.append(cur)
            a, b = adj[cur]
            prev, cur = cur, b if a == prev else a
        assert cur == x and len(path) >= 3
        result.append(path)
    return result


def edges_of(tables):
    return [(t[i - 1], x) for t in tables for i, x in enumerate(t)]


def halves(n, edges):
    """Two base nights for n = 1 mod 4, before translation."""
    m = n // 2
    h = m // 2
    if h % 2:
        # The two mixed edges at the repeated difference are antipodal
        # translates. Exchange their second endpoints for the second half.
        seen = {}
        for u, v in edges:
            x, y = sorted((u, v))
            if x < m <= y:
                d = (y - x) % m
                if d in seen:
                    break
                seen[d] = x, y
        else:
            raise ValueError("missing repeated mixed difference")
        a, b = seen[d]
        assert abs(a - x) == abs(b - y) == h
        swap = {tuple(sorted(e)): f for e, f in
                [((a, b), (a, y)), ((x, y), (x, b))]}
    else:
        swap = {}
    for row in (0, 1):
        night = []
        for u, v in edges:
            if row:
                u, v = swap.get(tuple(sorted((u, v))), (u, v))
            if u // m == v // m == row and abs(u - v) == h:
                night.extend(((u, 2 * m), (2 * m, v)))
            else:
                night.append((u, v))
        yield cycles(n, night)


def develop(n, edges):
    """Yield the nights. Only in order 1 mod 4 is diner n-1 absent initially."""
    m = (n - 1) // 2
    bases = list(halves(n, edges)) if n % 4 == 1 else [cycles(n, edges)]
    for i in range(m):
        base = bases[i // (m // len(bases))]
        perm = [(x + i) % m for x in range(m)]
        perm += [m + y for y in perm] + list(range(2 * m, n))
        yield [[perm[x] for x in t] for t in base]
