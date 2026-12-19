"""Reviewer's own checks for queue_treewidth (18 December 2026).

Written from PROOF.md alone, sharing no code with test.py, check.py or
family.py.  Run:  python3 recheck.py   (assertions must be enabled).

1. layers      Section 2: for homogeneous copies with every role increasing,
               "same layer" is an equivalence with convex classes and the
               whole order is layer by layer, block by block (exhaustive for
               3 copies of up to 4 roles).
2. chain       Section 2, chain rule: in the layered order of u copies the
               largest rainbow is at least the weight of every chain of layer
               intervals (random graphs, exact rainbow by brute force).
3. capacity    Section 3: c retained vertices and c siblings beyond them make
               a rainbow of size c; and the score rises after a replacement
               (random edge sets, score computed from its definition).
4. returning   Section 5, (3): the reversed matching of size r + t.
5. arithmetic  Section 6: no integer profile with n > 16 d satisfies (2) and
               (4) (own enumeration, every d, all partitions allowed by (2)),
               and the six-group example of "Where this approach stops" does.
"""
from itertools import combinations, permutations, product
from random import Random


# ----------------------------------------------------------------- helpers
def max_rainbow(pos, edges):
    """Largest set of pairwise strictly nested edges; pos maps vertex -> place."""
    iv = sorted({tuple(sorted((pos[a], pos[b]))) for a, b in edges},
                key=lambda e: e[1] - e[0])
    best = {}
    for a, b in iv:
        best[a, b] = 1 + max((s for (c, d), s in best.items() if a < c and d < b),
                             default=0)
    return max(best.values(), default=0)


# ------------------------------------------------------------------ 1 layers
def interleavings(seqs):
    """All merges of the given sequences keeping each one's internal order."""
    seqs = [list(s) for s in seqs]
    total = sum(map(len, seqs))
    out = []

    def go(idx, acc):
        if len(acc) == total:
            out.append(tuple(acc))
            return
        for c, s in enumerate(seqs):
            if idx[c] < len(s):
                idx[c] += 1
                acc.append(s[idx[c] - 1])
                go(idx, acc)
                acc.pop()
                idx[c] -= 1
    go([0] * len(seqs), [])
    return out


def check_layers(m):
    copies = 3
    seen = 0
    for order in interleavings([[(c, v) for v in range(m)] for c in range(copies)]):
        pos = {x: i for i, x in enumerate(order)}
        # every role increases with the copy index
        if any(pos[c, v] > pos[c + 1, v] for c in range(copies - 1) for v in range(m)):
            continue
        # pairs of copies alike
        def pattern(i, j):
            both = sorted([(i, v) for v in range(m)] + [(j, v) for v in range(m)],
                          key=pos.get)
            return tuple((0 if c == i else 1, v) for c, v in both)
        pats = {pattern(i, j) for i, j in combinations(range(copies), 2)}
        if len(pats) != 1:
            continue
        seen += 1
        same = lambda v, w: v == w or all(
            pos[i, max(v, w)] < pos[j, min(v, w)]
            for i, j in combinations(range(copies), 2))
        # dichotomy for v < w: same layer, or all v before all w
        for v, w in combinations(range(m), 2):
            assert same(v, w) or all(pos[i, v] < pos[j, w]
                                     for i in range(copies) for j in range(copies))
        # equivalence with convex classes
        for v, w, y in product(range(m), repeat=3):
            if same(v, w) and same(w, y):
                assert same(v, y)
        for v, w, y in combinations(range(m), 3):
            if same(v, y):
                assert same(v, w) and same(w, y)
        # the order is layer by layer, block by block
        layer = [0] * m
        for v in range(1, m):
            layer[v] = layer[v - 1] + (0 if same(v - 1, v) else 1)
        assert list(order) == sorted(order, key=lambda x: (layer[x[1]], x[0], x[1]))
    return seen


# ------------------------------------------------------------------- 2 chain
def check_chain(rng, trials):
    for _ in range(trials):
        m = rng.randrange(2, 7)
        layer = [0]
        for _ in range(m - 1):
            layer.append(layer[-1] + rng.randrange(2))
        nl = layer[-1] + 1
        edges = [e for e in combinations(range(m), 2) if rng.random() < 0.5]
        one = {v: v for v in range(m)}
        w = {}
        for x in range(nl):
            for y in range(x, nl):
                cell = [(a, b) for a, b in edges if (layer[a], layer[b]) == (x, y)]
                w[x, y] = max_rainbow(one, cell)
        # heaviest chain of distinct intervals under inclusion
        heavy = {}
        for x, y in sorted(w, key=lambda e: e[1] - e[0]):
            inner = max((heavy[a, b] for a, b in heavy
                         if x <= a and b <= y and (a, b) != (x, y)), default=0)
            heavy[x, y] = inner + w[x, y]
        q = max(heavy.values())
        u = q + 2
        order = sorted(product(range(u), range(m)), key=lambda t: (layer[t[1]], t[0], t[1]))
        pos = {x: i for i, x in enumerate(order)}
        big = [((c, a), (c, b)) for c in range(u) for a, b in edges]
        assert max_rainbow(pos, big) >= q


# ---------------------------------------------------------------- 3 capacity
def score(span, edges):
    lo, hi = span
    above = [(a, b) for a, b in edges if a < lo and hi < b]
    ident = {v: v for e in edges for v in e}
    e = max_rainbow(ident, above)
    # is there a longest chain with one more edge inside it sharing one end?
    for a, b in edges:
        if (a == lo and b > hi) or (a < lo and b == hi):
            outer = [(c, d) for c, d in above if c < a and b < d]
            if max_rainbow(ident, outer) == e:
                return 2 * e + 1
    return 2 * e


def check_capacity(rng, trials):
    for c in range(1, 7):
        kept = list(range(c))
        sib = list(range(c + 1, 2 * c + 1))      # beyond the response at place c
        pos = {v: v for v in range(2 * c + 1)}
        assert max_rainbow(pos, product(kept, sib)) == c
    for _ in range(trials):
        size = rng.randrange(2, 6)
        pts = sorted(rng.sample(range(1, 13), size + 1))
        x = rng.choice(pts[1:-1])                # inside response
        group = [p for p in pts if p != x]
        edges = set(combinations(pts, 2))        # the bag after the response is a clique
        edges |= {e for e in combinations(range(14), 2) if rng.random() < 0.15}
        old = score((group[0], group[-1]), edges)
        drop_lo = sorted(group[1:] + [x])
        drop_hi = sorted(group[:-1] + [x])
        new_lo = score((drop_lo[0], drop_lo[-1]), edges)
        new_hi = score((drop_hi[0], drop_hi[-1]), edges)
        assert max(new_lo, new_hi) > old
        if old % 2 == 0:                         # "for even score drop either extreme"
            assert min(new_lo, new_hi) > old


# --------------------------------------------------------------- 4 returning
def check_return():
    for r, t in product(range(0, 6), range(1, 6)):
        for g in range(r + 1):
            # layer Y: g old, t children, r-g old; layer B: r reserves, t fixed, r reserves
            old = list(range(g)) + list(range(g + t, r + t))
            kids = list(range(g, g + t))
            base = r + t
            left = list(range(base, base + r))
            fixed = list(range(base + r, base + r + t))
            right = list(range(base + r + t, base + 2 * r + t))
            edges = list(product(old, left + right)) + list(product(kids, fixed))
            pos = {v: v for v in range(base + 2 * r + t)}
            assert max_rainbow(pos, edges) >= r + t
            # the same with layer B to the left of layer Y
            mirror = {v: -v for v in pos}
            assert max_rainbow(mirror, edges) >= r + t


# -------------------------------------------------------------- 5 arithmetic
def survives(sizes, n, d):
    """sizes non-increasing, R = sizes[0]; do (2) and (4) all hold?"""
    R, m = sizes[0], len(sizes)
    if m * R - n > 2 * d:
        return False
    for t in range(1, R + 1):
        T = sum(s for s in sizes if s < t)
        if n > 3 * t + R * (1 + 2 * (d // t) + 2 * ((d + T) // t)):
            return False
    return True


def profiles(n, R, d):
    """Non-increasing lists with first entry R, sum n, at least two entries,
    and total deficit sum(R - r_i) at most 2d."""
    def go(rest, cap, slack, acc):
        if rest == 0:
            if len(acc) >= 2:
                yield tuple(acc)
            return
        for s in range(min(cap, rest), 0, -1):
            if R - s > slack:
                break
            acc.append(s)
            yield from go(rest - s, s, slack - (R - s), acc)
            acc.pop()
    if R <= n:
        yield from go(n - R, R, 2 * d, [R])


def check_arithmetic(limit):
    count = 0
    for n in range(7, limit + 1):
        for d in range(0, (n - 1) // 16 + 1):
            assert 16 * d < n
            for R in range(1, n):
                for sizes in profiles(n, R, d):
                    count += 1
                    assert not survives(sizes, n, d), (n, d, sizes)
    # the example at the end of PROOF.md: six groups of size R and d = R
    for R in range(1, 40):
        assert survives((R,) * 6, 6 * R, R)
    # and small n are not excluded by the arithmetic, as PROOF.md says (n >= 7 is used)
    assert survives((1, 1), 2, 0) and survives((1, 1, 1), 3, 0)
    assert survives((2, 2), 4, 0) and survives((3, 3), 6, 0)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = Random(20261218)
    for m in (1, 2, 3, 4):
        print("layers: roles", m, "homogeneous orders checked", check_layers(m))
    check_chain(rng, 3000)
    print("chain rule: 3000 random layered graphs passed")
    check_capacity(rng, 20000)
    print("capacity and score: passed")
    check_return()
    print("return matching: passed")
    print("arithmetic: profiles excluded", check_arithmetic(120))
