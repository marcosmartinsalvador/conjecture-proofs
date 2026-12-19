"""Second review, own code: the chain rule of Section 2 of PROOF.md.

One copy is a graph on roles 0..N-1 in this order, cut into layers
(intervals of roles).  For u copies the layout is: layer by layer, and
inside a layer copy by copy.  For every graph on up to 5 roles and every
cut into layers (and random ones on 6 to 8 roles) compute

  D_X      largest rainbow inside layer X in one copy,
  w(X,Y)   largest rainbow of edges between layers X and Y in one copy,
  W        largest total weight of a chain of layer intervals,
  R(u)     largest rainbow of the real layout with u copies,

and check R(u) >= min(W, u - 1) for u = 1..6.  This is what the proof
uses: with q + 2 copies and no rainbow of size q + 1, every chain weighs
at most q.  (Also R(u) <= W, which the proof does not need.)

Run with assertions on:  python3 chain_check.py
"""
from itertools import combinations
from random import Random


def rainbow(intervals):
    """Longest chain of strictly nested intervals (a < c < d < b)."""
    best = {}
    for a, b in sorted(set(intervals), key=lambda e: e[1] - e[0]):
        best[a, b] = 1 + max((s for (c, d), s in best.items() if a < c and d < b),
                             default=0)
    return max(best.values(), default=0)


def one(N, edges, cuts, umax=6):
    layer = [sum(v >= c for c in cuts) for v in range(N)]
    nl = layer[-1] + 1
    cell = {}
    for a, b in edges:
        cell.setdefault((layer[a], layer[b]), []).append((a, b))
    weight = {ij: rainbow(es) for ij, es in cell.items()}
    # heaviest chain of distinct intervals under inclusion, by interval length
    heavy = {}
    for length in range(nl):
        for i in range(nl - length):
            j = i + length
            inner = max((heavy[x, y] for x in range(i, j + 1) for y in range(x, j + 1)
                         if (x, y) != (i, j)), default=0)
            heavy[i, j] = inner + weight.get((i, j), 0)
    W = max(heavy.values(), default=0)
    for u in range(1, umax + 1):
        order = sorted(((layer[v], c, v) for c in range(u) for v in range(N)))
        pos = {(c, v): p for p, (_, c, v) in enumerate(order)}
        real = rainbow([(pos[c, a], pos[c, b]) for c in range(u) for a, b in edges])
        assert real >= min(W, u - 1), (N, edges, cuts, u, real, W)
        assert real <= W, (N, edges, cuts, u, real, W)
    return W


def subsets(items):
    items = list(items)
    for r in range(len(items) + 1):
        yield from combinations(items, r)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    count = 0
    for N in range(1, 6):
        pairs = list(combinations(range(N), 2))
        for edges in subsets(pairs):
            for cuts in subsets(range(1, N)):
                one(N, edges, cuts)
                count += 1
    print("all graphs on up to 5 roles, all cuts:", count, "cases, chain rule holds")
    rng = Random(20261219)
    big = 0
    for _ in range(4000):
        N = rng.randrange(6, 9)
        pairs = list(combinations(range(N), 2))
        p = rng.choice((0.3, 0.5, 0.8, 1.0))
        edges = [e for e in pairs if rng.random() < p]
        cuts = [c for c in range(1, N) if rng.random() < rng.choice((0.2, 0.5, 0.8))]
        big = max(big, one(N, edges, cuts))
        count += 1
    print("random graphs on 6 to 8 roles: 4000 cases, largest chain weight", big)
