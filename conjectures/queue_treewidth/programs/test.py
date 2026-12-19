"""Small independent checks for the candidate in PROOF.md. Run with assertions."""

from collections import defaultdict
from itertools import combinations, permutations, product
from math import comb
from random import Random

from check import check_graph, exact, rainbow
from family import instance


def subsets(items):
    items = list(items)
    for count in range(len(items) + 1):
        yield from combinations(items, count)


def test_bags():
    for k, height, fan, copies in product(range(2, 7), range(5), (1, 2), (1, 3)):
        graph = instance(k, height, fan, copies)
        assert check_graph(graph, k) == min(k, max(1, height))
        # Count H by bag cardinalities, without generating the graph again.
        counts, total = {1: copies}, copies + 1
        for _ in range(height):
            nxt = defaultdict(int)
            for s, count in counts.items():
                for j in range(1, min(k, s) + 1):
                    nxt[j+1] += fan * count * comb(s, j)
            total += sum(nxt.values())
            counts = nxt
        assert graph["order"] == total
    bad = instance(2, 1, 1, 2)
    bad["parents"][-1] = 0  # disconnect occurrences of the second root
    try:
        check_graph(bad, 2)
    except AssertionError:
        pass
    else:
        raise AssertionError("checker missed broken running intersection")


def test_search():
    for params in [(2, 0, 1, 1), (2, 1, 2, 2), (2, 2, 1, 1), (3, 2, 1, 1)]:
        graph = instance(*params)
        cost, order = exact(graph)
        brute = min(rainbow(p, graph["edges"]) for p in permutations(order))
        assert cost == brute == rainbow(order, graph["edges"])
        print("exact", params, cost, order)
    for k in (3, 4):
        graph = instance(k, 3, 1, 1)
        cost, order = exact(graph)
        assert cost == rainbow(order, graph["edges"]) == 2
        print("exact", (k, 3, 1, 1), cost, order)
    # A path down H, always requesting the whole bag, builds K_s.
    for s in range(2, 8):
        graph = dict(order=s, edges=list(combinations(range(s), 2)))
        assert exact(graph)[0] == s // 2


def test_chain():
    # Compute the heaviest interval chain, then actually expand the copies
    # and measure strict nesting on their vertices. No public vertex needed.
    for n in range(1, 5):
        for edges in subsets(combinations(range(n), 2)):
            for cuts in subsets(range(1, n)):
                layer = [sum(i >= c for c in cuts) for i in range(n)]
                cells = defaultdict(list)
                for a, b in edges:
                    cells[layer[a], layer[b]].append((a, b))
                price = {}
                for i, j in sorted(cells, key=lambda e: e[1]-e[0]):
                    inner = max((value for (x, y), value in price.items()
                                 if i <= x and y <= j), default=0)
                    price[i, j] = inner + rainbow(range(n), cells[i, j])
                copies = range(max(1, len(cells)))
                order = sorted(product(copies, range(n)),
                               key=lambda x: (layer[x[1]], *x))
                expanded = [((c, a), (c, b)) for c in copies for a, b in edges]
                assert rainbow(order, expanded) == max(price.values(), default=0)


def test_return():
    # Y has r old vertices and a batch of t new vertices in gap g.
    # B has t fixed vertices between two sets of r reserve siblings.
    # Include only the three required complete bipartite graphs.
    for r, t in product(range(1, 9), repeat=2):
        for g in range(r+1):
            old = [*range(g), *range(g+t, r+t)]
            fixed = range(2*r+t, 2*r+2*t)
            reserves = [*range(r+t, 2*r+t), *range(2*r+2*t, 3*r+2*t)]
            edges = [*product(old, reserves), *product(range(g, g+t), fixed)]
            assert rainbow(range(3*r+2*t), edges) == r+t


def score(interval, edges):
    left, right = interval
    enclosing = [(a, b) for a, b in edges if a < left and right < b]
    size = rainbow(range(10), enclosing)
    for u, v in edges:
        if (u == left and right < v) or (u < left and right == v):
            if rainbow(range(10), [(a, b) for a, b in enclosing
                                   if a < u and v < b]) == size:
                return 2*size+1
    return 2*size


def test_replacement():
    rng = Random(1967)
    for points in subsets(range(8)):
        if len(points) < 3:
            continue
        for x in points[1:-1]:
            # Clique before and after the inside response x.
            edges = set(combinations(points, 2))
            for _ in range(10):
                edges.update(e for e in combinations(range(10), 2)
                             if rng.randrange(12) == 0)
                old = score((points[0], points[-1]), edges)
                assert max(score((points[1], points[-1]), edges),
                           score((points[0], points[-2]), edges)) > old


def partitions(total, cap):
    if not total:
        yield ()
    for i in range(min(total, cap), 0, -1):
        for rest in partitions(total-i, i):
            yield (i, *rest)


def test_profiles():
    # Integer profiles with n > 16d satisfying (2) are almost rectangular.
    # Enumerate their deficits, then evaluate the exact floors in (4).
    count = 0
    for n in range(7, 161):
        d = (n-1)//16  # hardest possible integer below the bound
        for R in range(1, n):
            for m in range((n+R-1)//R, (n+2*d)//R+1):
                for deficit in partitions(m*R-n, R-1):
                    if len(deficit) >= m:
                        continue
                    count += 1
                    small = [R-i for i in deficit]
                    assert any(3*t + R*(1 + 2*(d//t) +
                               2*((d+sum(v for v in small if v < t))//t)) < n
                               for t in range(1, R+1))
    print("profiles excluded", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for test in (test_bags, test_search, test_chain, test_return,
                 test_replacement, test_profiles):
        test()
        print(test.__name__, "passed")
