"""Small independent checks. Run with python3 check.py, no dependencies."""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import permutations, product
from pathlib import Path

from family import graph, parameters

spec = spec_from_file_location("layout", Path(__file__).resolve().parents[2]
                              / "queue_treewidth" / "programs" / "check.py")
layout = module_from_spec(spec)
spec.loader.exec_module(layout)


def models():
    for g, a, d, b in product((1, 2), (1, 2), range(3), (1, 2, 3)):
        G = graph(g, a, d, b)
        layout.check_graph(G, 2*g+d*(a+1))
        rows, cols = set(G["rows"]), set(G["columns"])
        assert not rows & cols and len(rows | cols) == G["order"]
        assert all(x in rows and y in cols for x, y in G["edges"])
        f = b*(2*g)**a
        assert len(cols) == f**d
        assert len(rows) == (2*g+b)*sum(f**i for i in range(d))
        # Recover each column's full neighbourhood from its ancestor
        # bags. The leaf bag contains exactly those row vertices.
        adj = {y: set() for y in cols}
        for x, y in G["edges"]:
            adj[y].add(x)
        for bag in G["bags"]:
            if bag[-1] in cols:
                assert set(bag[:-1]) == adj[bag[-1]]
                assert 2*d <= len(bag)-1 <= d*(a+1)
    for k in range(128, 20000):
        g, a, d, b = parameters(k)
        assert 2*g+d*(a+1) <= k
        assert 2**a > k*k >= g*d
        assert 60*(k-1).bit_length()*d*g >= k*k
    print("Bags, incidence, counts and parameters passed")


def ranks(edges, row_order, col_order):
    """Longest chain ending at each edge, using strict comparisons."""
    x = {v: i for i, v in enumerate(row_order)}
    y = {v: i for i, v in enumerate(col_order)}
    rank = {}
    for u, v in sorted(edges, key=lambda e: y[e[1]]):
        rank[u, v] = 1+max((t for (r, c), t in rank.items()
                             if x[r] > x[u] and y[c] < y[v]), default=0)
    return rank


def layouts():
    for args in [(1, 1, 0, 1), (1, 1, 1, 1), (1, 1, 1, 2), (1, 2, 1, 1),
                 (1, 1, 2, 1)]:
        G = graph(*args)
        q, order = layout.exact(G)
        assert q == layout.rainbow(order, G["edges"])
        if G["order"] <= 8:
            best = 100
            for p in permutations(order):
                cost = layout.rainbow(p, G["edges"])
                w = max(ranks(G["edges"], p, p).values(), default=0)
                assert w <= 2*cost
                best = min(best, cost)
            assert best == q
        print("Exact", args, "vertices", G["order"], "queues", q, "order", order)


def fast_ranks(G, adj, order):
    # Prefix maxima over reversed row positions. Defer updates until a
    # whole column has been scored, so it cannot occur twice in a chain.
    row_id = {v: len(G["rows"])-i for i, v in enumerate(G["rows"])}
    bit = [0]*(len(row_id)+1)
    rt = {}
    for y in order:
        for x in adj[y]:
            j = row_id[x]-1
            r = 1
            while j:
                r = max(r, bit[j]+1)
                j -= j & -j
            rt[x, y] = r
        for x in adj[y]:
            j = row_id[x]
            while j < len(bit):
                bit[j] = max(bit[j], rt[x, y])
                j += j & -j
    return rt


def samples():
    # Use the full sufficient branch count. Put the eight tuples on
    # {0,1} first in each run, giving layers of different support sizes.
    g, a, U = 2, 3, 6
    r = 2*g
    b = 2*(r+1)*U**2+1
    G = graph(g, a, 1, b)
    layout.check_graph(G, r+a+1)
    adj = {v: [] for v in G["columns"]}
    for x, y in G["edges"]:
        adj[y].append(x)
    order = sorted(G["columns"], key=lambda y: (max(adj[y][1:]) >= 2, y))
    ranks = fast_ranks(G, adj, order)
    assert max(ranks.values()) <= U < 2**a
    supports, marks, labels = {}, {}, {}
    for i, y in enumerate(order):
        z, *old = adj[y]
        L = ranks[z, y]
        labels[y] = i*U//len(order)
        types = [(L, None, labels[y])]+[(L, x, ranks[x, y]) for x in old]
        for key in types:
            marks.setdefault(key, set()).add(z)
        supports.setdefault((z, L), set()).update(old)
    excluded = {z for group in marks.values() for z in (min(group), max(group))}
    assert len(excluded) < b
    z = min(set(G["rows"][r:])-excluded)
    small = [P for (v, _), P in supports.items() if z == v and len(P) <= g]
    assert small
    # Every tuple is represented. Count the choices outside all small
    # supports and check that all their layers have large support.
    outside = [y for y in order if adj[y][0] == z and
               all(not set(adj[y][1:]) <= P for P in small)]
    assert len(outside) >= r**a-U*g**a > 0
    assert all(len(supports[z, ranks[z, y]]) > g for y in outside)
    print("Sample avoidance:", len(outside), "tuples outside small supports")


def bracketing():
    # A two-level example. Fault-test the rank argument with actual
    # longest chains. Use fewer branches than the sufficient bound
    # and check directly that the unmarked branches exist.
    a, b = 4, 12
    G = graph(1, a, 2, b)
    adj = {v: [] for v in G["columns"]}
    for x, y in G["edges"]:
        adj[y].append(x)
    size = b*2**a
    # Each tuple is a separate copy. In each of two runs scan the
    # branches in order with the matching half of the copies.
    order = sorted(G["columns"], key=lambda y: (adj[y][1], y))
    rt = fast_ranks(G, adj, order)
    U = max(rt.values())
    assert U < 2**a

    def witness(cols, label, level, start=0):
        if not level:
            return label[cols[0]], set()
        # The last level contributes either two or three distinct rows.
        # z is always first within a level. Recover its position from
        # the known structure of the tuple copy.
        stop = (lambda y: 1 + len(set(copies[y]))) if level == 2 else (lambda y: len(adj[y]))
        layer = {y: rt[adj[y][start], y] for y in cols}
        assert sorted(label[y] for y in cols) == [label[y] for y in cols]
        marks = {}
        for y in cols:
            z = adj[y][start]
            L = layer[y]
            types = [(L, None, label[y])]
            types.extend((L, x, rt[x, y]) for x in adj[y][start+1:stop(y)])
            for key in types:
                marks.setdefault(key, set()).add(z)
        excluded = {z for group in marks.values() for z in (min(group), max(group))}
        z = min({adj[y][start] for y in cols}-excluded)
        inside = [y for y in cols if adj[y][start] == z]
        assert [layer[y] for y in inside] == sorted(layer[y] for y in inside)
        for L in {layer[y] for y in inside}:
            part = [y for y in inside if layer[y] == L]
            assert len({label[y] for y in part}) == 1
            old = {x for y in part for x in adj[y][start+1:stop(y)]}
            for x in old:
                t = next(rt[x, y] for y in part if x in adj[y])
                assert {v for y in part for v in adj[y] if rt[v, y] == t} == {x}
        # Pick the tuple (0,0,0,1), which touches both old rows.
        child = sorted(inside)[(size if level == 2 else 1):2*(size if level == 2 else 1)]
        L, used = witness(child, layer, level-1, stop(child[0]))
        y = next(y for y in child if layer[y] == L)
        t = rt[adj[y][start+1], y]
        assert t not in used
        return label[y], used | {t}

    tuples = list(product(range(2), repeat=a))
    copies = {y: tuples[(i//size) % len(tuples)] for i, y in enumerate(G["columns"])}
    labels = {y: i*U//len(order) for i, y in enumerate(order)}
    _, used = witness(order, labels, 2)
    assert len(used) >= 2
    print("Two-level rank induction:", len(order), "columns, width", U)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    models()
    layouts()
    samples()
    bracketing()
