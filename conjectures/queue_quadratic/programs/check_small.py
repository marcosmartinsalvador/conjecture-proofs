"""Small structural tests for the two graph descriptions. Run with Python 3.

All parameters here are scaled down. No inference about the asymptotic
lower bound uses these experiments.
"""
from collections import defaultdict
from itertools import chain, combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "queue_treewidth"
                       / "programs"))
from check import check_graph, exact, rainbow  # noqa: E402


class Graph:
    def __init__(self):
        self.data = dict(order=0, edges=[], bags=[], parents=[])
        self.rows = {}
        self.columns = {}
        self.cuts = []

    def vertex(self):
        v = self.data["order"]
        self.data["order"] += 1
        return v

    def row(self, birth):
        v = self.vertex()
        self.rows[v] = birth
        return v

    def bag(self, parent, rows, column=False):
        i = len(self.data["bags"])
        vertices = sorted(set(rows))
        if column:
            y = self.vertex()
            self.columns[y] = tuple(vertices)
            self.data["edges"].extend((x, y) for x in vertices)
            vertices.append(y)
        self.data["parents"].append(parent)
        self.data["bags"].append(vertices)
        return i

    def verify(self, width):
        observed = check_graph(self.data, width)
        assert set(self.rows).isdisjoint(self.columns)
        assert all(x in self.rows and y in self.columns for x, y in self.data["edges"])
        # Put all rows first, and colour every incidence by the birth
        # step of the row. Compare only across strictly different columns.
        last = {}
        for neighbours in self.columns.values():
            for x in neighbours:
                assert last.get(self.rows[x], -1) <= x
            for x in neighbours:
                c = self.rows[x]
                last[c] = max(last.get(c, -1), x)
        q = None
        if self.data["order"] <= 10:
            q, order = exact(self.data)
            assert q == rainbow(order, self.data["edges"])
        print("vertices", self.data["order"], "edges", len(self.data["edges"]),
              "bag width", observed, "exact queue-number", q if q else "skipped")


def universal(k, height, multiplicity):
    """One representative per allowed subset and branch. Omit unused codes."""
    graph = Graph()

    def extend(parent, keep, level):
        t = graph.row(level)
        active = keep + (t,)
        bag = graph.bag(parent, active, column=True)
        if level == height:
            return
        for size in range(min(k, len(active) + 1)):
            for subset in combinations(active, size):
                for _ in range(multiplicity):
                    extend(bag, subset, level + 1)

    extend(None, (), 0)
    return graph


def packets(depth, copies, draws, multiplicity):
    """The construction in Section 2, with indices in order of creation."""
    graph = Graph()
    groups = []

    def postorder(h):
        if h:
            yield from postorder(h - 1)
            yield from postorder(h - 1)
        yield h

    steps = list(postorder(depth))

    def visit(i, stack, parent):
        if i == len(steps):
            assert len(stack) == 1
            graph.bag(parent, stack[0], column=True)
            return
        active = set(chain.from_iterable(stack))
        cut = frozenset(active)
        start = len(graph.columns)
        if steps[i]:
            pool = stack[-2] + stack[-1]
            rest = stack[:-2]
        else:
            x = graph.row(2*i)
            active.add(x)
            pool, rest = (x,), stack
        pre = graph.bag(parent, active)
        branches = []
        groups.append((active, branches))
        for _ in range(multiplicity):
            z = graph.row(2*i + 1)
            branch = graph.bag(pre, active | {z})
            lo = len(graph.columns)
            for sample in product(pool, repeat=draws):
                visit(i + 1, rest + ((z,) * copies + sample,), branch)
            branches.append((z, lo, len(graph.columns)))
        if draws >= 2 and cut:
            graph.cuts.append((cut, start, len(graph.columns)))

    visit(0, (), None)
    leaves = 2**depth
    assert len(graph.columns) == (multiplicity**len(steps)
                                  * (2*(copies+draws))**(draws*(leaves-1)))
    return graph, groups


def check_intervals(graph, groups):
    """Use birth step as colour. Test (1), (2) and interval exclusivity.

    A row introduced at a given step is used only below that choice.
    The birth colours are monotone in the two creation orders.
    """
    columns = list(graph.columns.values())
    checked = gaps = 0
    for shared, group in groups:
        visits = defaultdict(list)
        intervals = {}
        for z, start, end in group:
            places = [i for i in range(start, end) if z in columns[i]]
            if not places:
                continue
            left, right = places[0], places[-1]
            intervals[z] = left, right
            for i in range(left, right + 1):
                for x in columns[i]:
                    if x in shared:
                        visits[graph.rows[z], x, graph.rows[x]].append((z, i))
        marks = {entry[0] for hits in visits.values() for entry in (hits[0], hits[-1])}
        verified = set()
        for (_, x, colour), hits in visits.items():
            for z, i in hits:
                if z in marks:
                    continue
                left, right = intervals[z]
                assert hits[0][1] < left <= i <= right < hits[-1][1]
                if (z, x) not in verified:
                    for j in range(left, right + 1):
                        assert all(u == x or graph.rows[u] != colour for u in columns[j])
                    verified.add((z, x))
                checked += 1
                gaps += z not in columns[i]
    print("bracketed incidences", checked, "without selector at that column", gaps)
    return checked, gaps


def check_minors(g, d, s):
    """For every cut find a distinct terminal column for every pair."""
    columns = list(g.columns.values())
    width = max(len(cut) for cut, _, _ in g.cuts)
    assert sum(min(s+1, 3*2**h-1) for h in range(d)) <= width
    for cut, start, end in g.cuts:
        need = {frozenset(pair) for pair in combinations(cut, 2)}
        for neighbours in columns[start:end]:
            need.discard(cut.intersection(neighbours))
        assert not need
    observed = max(map(len, g.data["bags"])) - 1
    assert width - 1 <= observed <= width + 1
    print("stack cuts with all pair witnesses", len(g.cuts), "max live rows", width)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k, h, branches in [(1, 2, 1), (2, 1, 2), (3, 3, 2), (4, 4, 2)]:
        g = universal(k, h, branches)
        g.verify(k)
        assert len(set(g.rows.values())) == h + 1
        p = min(k-1, h, branches)
        if p:
            # Search for a common p-set of rows on p distinct columns.
            counts = defaultdict(int)
            for column in g.columns.values():
                for group in combinations(column, p):
                    counts[group] += 1
            assert max(counts.values()) >= p
    for d, b, s, m in [(1, 1, 1, 1), (1, 1, 2, 5), (2, 1, 1, 2), (2, 1, 1, 3), (2, 1, 2, 1)]:
        g, groups = packets(d, b, s, m)
        g.verify((d+1)*(b+s)+1)
        assert len(set(g.rows.values())) == 3*2**d-1
        if s >= 2:
            check_minors(g, d, s)
        if m > 2:
            checked, gaps = check_intervals(g, groups)
            assert checked > gaps > 0


if __name__ == "__main__":
    main()
