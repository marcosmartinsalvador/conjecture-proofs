"""Exact test of the construction: no segment between two of the points crosses a triangle of the
family, for n = 4, ..., N (default 14). Whole numbers only."""
import sys
from itertools import combinations


def points(n):
    L = 2 * n
    q = 24 * L + 1
    return {i: (q ** (2 * L - x) + q ** (2 * x), q ** (L + x) + q ** (2 * L - 2 * x), x)
            for i in range(1, n + 1) for x in [2 * i - 1]}


def sign(a, b, c, d):
    u, v, w = ([p[k] - a[k] for k in range(3)] for p in (b, c, d))
    z = (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
         + u[2] * (v[0] * w[1] - v[1] * w[0]))
    return (z > 0) - (z < 0)


for n in range(4, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 15):
    P = points(n)
    family = {t for t in combinations(range(1, n + 1), 3) if sum(t) in (n + 1, 2 * n + 1)}
    s = {q: sign(*(P[i] for i in q)) for q in combinations(range(1, n + 1), 4)}
    assert 0 not in s.values()
    for five in combinations(range(1, n + 1), 5):
        side = [(-1) ** i * s[five[:i] + five[i + 1:]] for i in range(5)]
        for e in (1, -1):
            part = tuple(x for x, y in zip(five, side) if y == e)
            assert len(part) != 3 or part not in family, (n, five)
    pairs = [e for t in family for e in combinations(t, 2)]
    assert len(pairs) == len(set(pairs)) and 6 * len(family) >= n * (n - 3)
    print(n, "points:", len(family), "triangles, no crossing, no common edge; n(n-1)/6 =",
          round(n * (n - 1) / 6, 2))
