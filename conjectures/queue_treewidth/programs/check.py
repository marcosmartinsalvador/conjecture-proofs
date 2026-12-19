"""Independent bag checks and exact queue-number by vertex-order search."""
import argparse
from itertools import combinations
import json
import sys


def check_graph(graph, k):
    n, edges = graph["order"], graph["edges"]
    parents, bags = graph["parents"], graph["bags"]
    assert n >= 1 and len(bags) == len(parents)
    assert parents[0] is None
    cover = set()
    seen = set()
    for i, bag in enumerate(bags):
        assert len(set(bag)) == len(bag) <= k + 1
        if i:
            assert 0 <= parents[i] < i
            # A previous occurrence needs an unbroken path to this bag.
            assert seen.intersection(bag).issubset(bags[parents[i]])
        seen.update(bag)
        cover.update(combinations(sorted(bag), 2))
    assert seen == set(range(n))
    pairs = {tuple(sorted(e)) for e in edges}
    assert len(pairs) == len(edges) and pairs <= cover
    return max(map(len, bags)) - 1


def rainbow(order, edges):
    """Longest strict containment chain on the vertices already placed."""
    pos = {v: i for i, v in enumerate(order)}
    intervals = [tuple(sorted((pos[x], pos[y]))) for x, y in edges
                 if x in pos and y in pos]
    ranks = {}
    for a, b in sorted(intervals, key=lambda e: e[1]-e[0]):
        ranks[a, b] = 1 + max((s for (c, d), s in ranks.items()
                               if a < c and d < b), default=0)
    return max(ranks.values(), default=0)


def exact(graph):
    """Only for tiny instances. Completed intervals survive any continuation."""
    n, edges = graph["order"], graph["edges"]
    # Greedy insertion gives an initial upper bound.
    best = ()
    for v in range(n):
        best = min((best[:j] + (v,) + best[j:] for j in range(v+1)),
                   key=lambda order: rainbow(order, edges))
    cost = rainbow(best, edges)
    # Start with a large bag to expose obstructions early. Every order
    # arises by inserting each vertex at some gap in the current order.
    seed = tuple(max(graph.get("bags", [()]), key=len))
    sequence = seed + tuple(v for v in range(n) if v not in seed)

    def visit(order):
        nonlocal cost, best
        value = rainbow(order, edges)
        if value >= cost:
            return
        if len(order) == n:
            cost, best = value, order
            return
        v = sequence[len(order)]
        for j in range(len(order)+1):
            visit(order[:j] + (v,) + order[j:])

    visit(())
    return cost, best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--exact", action="store_true", help="factorial time")
    args = parser.parse_args()
    graph = json.load(sys.stdin)
    print("order", graph["order"], "edges", len(graph["edges"]),
          "width of supplied bags", check_graph(graph, args.k))
    if args.exact:
        print("queue-number and optimal order", exact(graph))
