#!/usr/bin/env python3
"""Tests the theorem on graphs, without using the proof.

    python3 test_statement.py            every graph with 3 to 11 points, random ones with 12 to 24

A graph on n points with all degrees at least 2n/3 is one whose complement has all degrees at most
floor(n/3) - 1. For n <= 11 that is at most 2, so the complement is a union of paths and cycles, and
all of them are listed. The program looks for the round order by backtracking. As a control it lowers
the degree by one and prints how many graphs then fail."""
import random
import sys

sys.setrecursionlimit(10000)


def square_cycle(n, adj):
    """A round order of all points with every two at distance one or two joined, or None."""
    if n <= 2:
        return list(range(n))
    full = (1 << n) - 1
    o = [0] * n

    def rec(k, used):
        if k == n:
            a, b = o[-2], o[-1]
            return bool(adj[a] >> o[0] & 1 and adj[b] >> o[0] & 1 and (n <= 3 or adj[b] >> o[1] & 1))
        c = adj[o[k - 1]] & adj[o[k - 2]] & ~used
        cand = [v for v in range(n) if c >> v & 1]
        cand.sort(key=lambda v: bin(adj[v] & full & ~used).count('1'))
        for v in cand:
            o[k] = v
            if rec(k + 1, used | 1 << v):
                return True
        return False

    for v in range(1, n):
        if adj[0] >> v & 1:
            o[0], o[1] = 0, v
            if rec(2, 1 | 1 << v):
                return list(o)
    return None


def is_square_cycle(n, adj, o):
    return sorted(o) == list(range(n)) and all(
        o[i] == o[(i + d) % n] or adj[o[i]] >> o[(i + d) % n] & 1 for i in range(n) for d in (1, 2))


def complement(n, edges):
    adj = [((1 << n) - 1) & ~(1 << v) for v in range(n)]
    for a, b in edges:
        adj[a] &= ~(1 << b)
        adj[b] &= ~(1 << a)
    return adj


def paths_and_cycles(n, maxdeg):
    """All graphs on n points with degrees at most maxdeg <= 2, one of each shape (lists of edges)."""
    parts = []
    for s in range(1, n + 1):
        if maxdeg >= 1 + (s > 2) or s == 1:
            parts.append((s, 0))
        if maxdeg >= 2 and s >= 3:
            parts.append((s, 1))

    def rec(left, i, start, edges):
        if left == 0:
            yield edges
            return
        for j in range(i, len(parts)):
            s, c = parts[j]
            if s <= left:
                e = [(start + t, start + t + 1) for t in range(s - 1)]
                if c:
                    e.append((start, start + s - 1))
                yield from rec(left - s, j, start + s, edges + e)
    yield from rec(n, 0, 0, [])


def random_graph(n, maxdeg, rng):
    """Edges added in a random order while all degrees stay at most maxdeg."""
    pairs = [(a, b) for a in range(n) for b in range(a)]
    rng.shuffle(pairs)
    deg, edges = [0] * n, []
    for a, b in pairs:
        if deg[a] < maxdeg and deg[b] < maxdeg:
            deg[a] += 1
            deg[b] += 1
            edges.append((a, b))
    return edges


def main():
    rng = random.Random(1962)
    bad = 0
    for n in range(3, 25):
        m = n // 3 - 1
        if m <= 2:
            graphs, kind = list(paths_and_cycles(n, m)), 'all'
        else:
            graphs, kind = [random_graph(n, m, rng) for _ in range(300)], 'random'
        fail = 0
        for e in graphs:
            adj = complement(n, e)
            assert all(3 * bin(a).count('1') >= 2 * n for a in adj)
            o = square_cycle(n, adj)
            if o is None:
                fail += 1
            else:
                assert is_square_cycle(n, adj, o)
        line = 'n = %2d: %4d graphs (%s), without the square of a Hamiltonian cycle: %d' % (n, len(graphs), kind, fail)
        if m + 1 <= 2:
            low = [complement(n, e) for e in paths_and_cycles(n, m + 1)]
            line += ';  one degree lower: %d of %d' % (sum(square_cycle(n, a) is None for a in low), len(low))
        print(line, flush=True)
        bad += fail
    print('counterexamples:', bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
