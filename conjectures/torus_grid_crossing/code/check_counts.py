"""Direct count of the quantities in PROOF.md, section 4, on small grids.

For every m, n in the range it builds each subdivision K(x, y) edge by edge, checks that it is
a subdivision of K_{3,3} inside the grid, counts for every relative position of two edges how
often they lie on remote paths, and compares the counts with the formulas of section 4. For
m <= n it also checks the claim of section 3 and that it is attained.

    python3 check_counts.py            sizes 3 <= m <= 12, 3 <= n <= 14 (a few seconds)
"""
import sys
from collections import Counter
from itertools import product


def paths(m, n, x, y):
    """The nine paths of K(x, y), as lists of edges ('r' or 'b', i, j)."""
    r = lambda i, j: ('r', i % m, j % n)
    b = lambda i, k: ('b', i % m, k % n)
    return {
        'pq': [b(0, 0)],
        'pt': [r(0, 0)],
        'pw': [r(-i, 0) for i in range(1, x + 1)] + [b(-x, 0)],
        'sq': [r(0, 1)],
        'st': [b(1, 0)],
        'sw': [r(-i, 1) for i in range(x + 1, m)],
        'uq': [b(0, k) for k in range(1, y)],
        'ut': [r(0, y)] + [b(1, k) for k in range(y, n)],
        'uw': [r(-i, y) for i in range(1, x + 1)] + [b(-x, k) for k in range(1, y)],
    }


def ends(e, m, n):
    c, i, j = e
    return [(i, j), ((i + 1) % m, j)] if c == 'r' else [(i, j), (i, (j + 1) % n)]


def check_subdivision(P, m, n, x, y):
    at = {'p': (0, 0), 's': (1, 1), 'u': (0, y), 'q': (0, 1), 't': (1, 0), 'w': (-x % m, 1)}
    assert len(set(at.values())) == 6
    inner = []
    for name, es in P.items():
        assert len(set(es)) == len(es)
        deg = Counter(v for e in es for v in ends(e, m, n))
        assert {v for v in deg if deg[v] == 1} == {at[name[0]], at[name[1]]}
        assert all(d <= 2 for d in deg.values())
        # a path and not a path with cycles: connected
        seen, todo = set(), [at[name[0]]]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo += [w for e in es for w in ends(e, m, n) if v in ends(e, m, n)]
        assert seen == set(deg)
        inner += [v for v in deg if deg[v] == 2]
    assert len(set(inner)) == len(inner) and not set(inner) & set(at.values())


def counts(m, n):
    """N for each pair of colours and relative position."""
    N = {'rb': Counter(), 'bb': Counter(), 'rr': Counter()}
    for x in range(1, m - 1):
        for y in range(2, n):
            P = paths(m, n, x, y)
            check_subdivision(P, m, n, x, y)
            for A, B in product(P, P):
                if A[0] == B[0] or A[1] == B[1]:
                    continue
                for (c, i, j), (d, k, l) in product(P[A], P[B]):
                    if c == 'r' and d == 'b':
                        N['rb'][(k - i) % m, (j - l) % n] += 1
                    elif c == d:
                        N[c + d][(k - i) % m, (l - j) % n] += 1
    return N


def formula(kind, D, H, m, n):
    if kind == 'rb':
        if D <= 1 and H <= 1:
            return 0
        if H <= 1:
            return m * (n - 2)
        if D <= 1:
            return n * (m - 2)
        return n * (m - 2) + 2 * H - 2 * D
    if kind == 'bb':
        if D == 0:
            return 0
        if H == 0:
            return (m - 1) * (n - 2) if D in (1, m - 1) else 2 * (n - 2)
        a, b = H - 1, n - 1 - H
        if D == 1:
            return (2 * m - 3) * a + 3 * b
        if D == m - 1:
            return (2 * m - 3) * b + 3 * a
        return 4 * (n - 2)
    if H == 0:
        return 0
    if D == 0:
        return (m - 2) * (n - 1) if H in (1, n - 1) else 2 * (m - 2)
    a, b = m - 1 - D, D - 1
    if H == 1:
        return 2 * a * (n - 2) + a + 3 * b
    if H == n - 1:
        return 2 * b * (n - 2) + b + 3 * a
    return 4 * (m - 2)


def main():
    M, L = (int(a) for a in sys.argv[1:3]) if len(sys.argv) > 2 else (12, 14)
    for m in range(3, M + 1):
        for n in range(3, L + 1):
            N = counts(m, n)
            for kind in N:
                for D, H in product(range(m), range(n)):
                    assert N[kind][D, H] == formula(kind, D, H, m, n), (m, n, kind, D, H)
            if m <= n:
                f = lambda k, D, H: N[k][D % m, H % n]
                total = max(max(
                    f('rb', D, H) + f('rb', 1 - D, H) + f('rb', D, 1 - H) + f('rb', 1 - D, 1 - H),
                    f('bb', D, H) + f('bb', -D, H) + f('bb', D, -H) + f('bb', -D, -H),
                    f('rr', D, H) + f('rr', -D, H) + f('rr', D, -H) + f('rr', -D, -H))
                    for D, H in product(range(m), range(n)))
                assert total == 4 * m * (n - 2), (m, n, total)
        print(f"m = {m}: all counts agree for n = 3..{L}")


if __name__ == '__main__':
    main()
