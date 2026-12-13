"""Finite checks for the large-order proof. Run with assertions enabled."""
from collections import Counter
from itertools import permutations

from construct import BLOCKS, select, templates
from rotate import cycles, halves
from test import triples


def check_blocks(pair):
    sums = []
    for straight, turn in pair:
        x, y = [path[0] for path in straight]
        assert 0 <= x < 4 and 4 <= y < 8
        signature = []
        for width, paths in [(2, straight), (4, turn)]:
            last = 4 * width
            ports = [x, y, x + last, y + last]
            ends = [(0, 3), (1, 2)] if width == 2 else [(0, 1), (2, 3)]
            assert [(path[0], path[-1]) for path in paths] == [
                (ports[i], ports[j]) for i, j in ends]
            assert sorted(z for path in paths for z in path) == list(range(last)) + ports[2:]
            edges = []
            for path in paths:
                for a, b in zip(path, path[1:]):
                    if a % 4 >= 2:
                        a, b = b, a
                    assert a % 4 < 2 <= b % 4
                    edges.append((a % 2, b % 2, a // 4 + b // 4))
            signature.append(edges)
        u, v = signature
        assert sorted(v) == sorted(u + [(i, j, s + 4) for i, j, s in u])
        sums.extend(u)
    assert sorted(sums) == [(i, j, s) for i in range(2) for j in range(2) for s in range(4)]


def check_template(t):
    n = sum(t.sizes)
    m = (n - 1) // 2
    h = m // 2
    d = 8 + t.t
    q = h + t.offset
    assert t.t >= 3 and h == d + t.p and d < q < m - d
    assert min(t.sizes) >= 3 and 0 <= t.pattern < len(BLOCKS)
    assert len(t.ends) % 2 == 0
    straight = t.owners == "-"
    if not straight:
        assert len(t.owners) == 4 and "2" in t.owners[:2] and "2" in t.owners[2:]

    # Every edge outside the strips must keep its difference in the
    # prescribed low or high range. Measure slopes per unit increase of w.
    count = Counter()
    end_edges = list(zip(t.ends[::2], t.ends[1::2]))
    for a, b in end_edges:
        x, y = sorted((a, b))
        assert x < y < n - (n % 4 == 1) and x < 2 * m
        if y >= 2 * m:
            count[y - 2 * m + 3, x // m] += 1
            continue
        i, j = sorted((x % m, y % m))
        delta = j - i
        slope = (t.lift(j, 1) - j - t.lift(i, 1) + i) // 2
        if delta <= t.t:
            assert slope == 0
        elif delta >= m - t.t:
            assert slope == 4
        else:
            assert d < delta < m - d and slope == 2
        if x // m == y // m:
            count[x // m, min(delta, m - delta)] += 1
        else:
            count[2, (y - x) % m] += 1

    # The two strips together supply the entire middle interval.
    for k in range(t.t + 1, d + 1):
        for key in [(0, k), (1, k), (2, k), (2, m - k)]:
            count[key] += 1
    want = Counter((i, k) for i in range(2) for k in range(1, h + 1)
                   if not (n % 4 == 2 and k == h))
    want.update((2, k) for k in range(m) if not (n % 4 == 0 and k == 0))
    want.update((3 + j, i) for j in range(n - 2 * m - (n % 4 == 1)) for i in range(2))
    if n % 8 == 5:
        [(kind, k)] = (count - want).elements()
        assert kind == 2
        want[2, k] += 1
        want[2, (k + h) % m] -= 1
        repeated = [sorted(e) for e in end_edges
                    if min(e) < m <= max(e) and (max(e) - min(e)) % m == k]
        (a, b), (x, y) = repeated
        assert abs(a - x) == abs(b - y) == h
        assert abs(t.lift(a, 1) - t.lift(x, 1)) == abs(t.lift(b, 1) - t.lift(y, 1)) == h + 4
    assert count == want

    # Read the components at width four. Check the owners in BOTH
    # half-periods, including when two of the lengths happen to coincide.
    before = None if straight else [0, 0]
    edges = t.edges((0, before))
    assert edges[:len(end_edges)] == end_edges
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    bases = halves(n, edges) if n % 4 == 1 else [cycles(n, edges)]
    ports = []
    for s in range(2):
        paths = list(t.paths(s, 0, None if straight else 0))
        ports.extend(path[0] for path in paths[:2])
    owners = "2222" if straight else t.owners
    for base in bases:
        assert len(base) == 3
        assert any(tuple(map(len, order)) == t.sizes and
                   all(x in order[int(i)] for i, x in zip(owners, ports))
                   for order in permutations(base))


def check_cover():
    count = 0
    for n in range(101, 133):
        for sizes in triples(n):
            a, b, c = sizes
            if n > 116 and b >= 20:
                continue
            t, (r, before) = select(sizes)
            assert r >= 0
            got = list(t.sizes)
            if t.owners == "-":
                assert r % 2 == 0 and b < 20
                got[2] += 16 * r
            else:
                for s in range(2):
                    k = before[s]
                    assert 0 <= k <= r
                    got[int(t.owners[2 * s])] += 8 * k
                    got[int(t.owners[2 * s + 1])] += 8 * (r - k)
                assert a < 20 or "0" in t.owners
                assert b < 20 or "1" in t.owners
            assert tuple(got) == sizes
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for pair in BLOCKS:
        check_blocks(pair)
    print(len(BLOCKS), "pairs of strip patterns")
    data = [t for group in templates().values() for t in group]
    for template in data:
        check_template(template)
    print(len(data), "end graphs,", sum(t.owners == "-" for t in data), "straight")
    print(check_cover(), "induction bases")
