"""Review program for queue_power (reviewing session, 19 December 2026). No dependencies.

Run from the repository root:  python3 conjectures/queue_power/checkers/limit_check.py

For small parameters it builds the graphs F_d with the author's generator and checks, with
code written for this review:

1. the bags the generator gives form a tree decomposition (every vertex in a bag, the bags
   of a vertex connected in the tree, every edge inside a bag) with at most
   2g + d(a+1) vertices in a bag, as the proof says;
2. the graph is bipartite with the stated parts, and every column has degree at most d(a+1);
3. the bags "everything on the way from the root to this node", taken in depth-first order,
   form a path decomposition with at most d(2g+1) + 1 vertices in a bag.

Point 3 gives the limit of this family. Queue-number is at most pathwidth (Wood 2002; the
row "pathwidth k" of Pupyrev's table), so F_d has queue-number at most d(2g+1), whatever
the number of branches. The proof gives at least dg/2. So these graphs cannot give more
than about four times the bound proved, and in particular nothing of order k^2.
"""
import sys
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path

spec = spec_from_file_location("family", Path(__file__).resolve().parents[1] / "programs" / "family.py")
family = module_from_spec(spec)
spec.loader.exec_module(family)


def check(g, a, d, b):
    G = family.graph(g, a, d, b)
    bags, parents = [set(x) for x in G["bags"]], G["parents"]
    n = G["order"]
    rows, cols = set(G["rows"]), set(G["columns"])
    assert not rows & cols and rows | cols == set(range(n))
    assert all(x in rows and y in cols for x, y in G["edges"])
    assert len(set(G["edges"])) == len(G["edges"])
    deg = {y: 0 for y in cols}
    for _, y in G["edges"]:
        deg[y] += 1
    assert all(v <= d * (a + 1) for v in deg.values())
    # 1. tree decomposition
    roots = [i for i, p in enumerate(parents) if p is None]
    assert roots == [0] and all(p is None or p < i for i, p in enumerate(parents))
    assert max(len(x) for x in bags) <= max(1, 2 * g + d * (a + 1))
    where = {v: [] for v in range(n)}
    for i, x in enumerate(bags):
        for v in x:
            where[v].append(i)
    for v, nodes in where.items():
        assert nodes, v
        s = set(nodes)
        tops = [i for i in nodes if parents[i] is None or parents[i] not in s]
        assert len(tops) == 1, (v, tops)      # connected: exactly one topmost node
    assert all(any(x in bag and y in bag for bag in bags) for x, y in G["edges"]) if n <= 400 \
        else all(any(x in bags[i] for i in where[y]) for x, y in G["edges"])
    # 3. path decomposition from root-to-node unions, in depth-first order (the generator
    #    numbers the nodes in depth-first order already)
    union = []
    for i, p in enumerate(parents):
        union.append(set(bags[i]) if p is None else union[p] | bags[i])
    width = max(len(x) for x in union)
    assert width <= d * (2 * g + 1) + 1, (width, d * (2 * g + 1) + 1)
    first, last = {}, {}
    for i, x in enumerate(union):
        for v in x:
            first.setdefault(v, i)
            last[v] = i
    for v in range(n):                         # the bags holding v are consecutive
        assert all(v in union[i] for i in range(first[v], last[v] + 1)), v
    for x, y in G["edges"]:
        assert max(first[x], first[y]) <= min(last[x], last[y])
    return n, max(len(x) for x in bags), width


if __name__ == "__main__":
    done = 0
    for g, a, d, b in product((1, 2, 3), (1, 2, 3), (0, 1, 2, 3), (1, 2, 3)):
        if b * (2 * g) ** a > 60 and d >= 2 or (b * (2 * g) ** a) ** d > 40000:
            continue
        n, tw, pw = check(g, a, d, b)
        done += 1
        if (g, a, b) in ((1, 2, 2), (2, 2, 1), (3, 1, 3)):
            print(f"g={g} a={a} d={d} branches={b}: {n} vertices, largest bag {tw} "
                  f"(allowed {max(1, 2*g+d*(a+1))}), path bags at most {pw} "
                  f"(allowed {d*(2*g+1)+1}); with the full number of branches the proof gives dg/2 = {d*g/2}")
    print(f"{done} parameter choices checked: tree decomposition, bipartite, column degrees, "
          f"path decomposition of width at most d(2g+1)")
