"""Planar layers of K_{m,n}. Run with m n to write one JSON rotation per line.

Rows have labels 0,...,m-1 and columns m,...,m+n-1. Entry v lists the
neighbours of v in cyclic order. See PROOF.md for the construction.
"""

import argparse
import json


def deal(pairs, available, n):
    """Give layer zero a usable pair first if its circle has changed."""
    if n % 2 and available and available[0] == 0:
        # The exceptional pair (n-1, 1), if needed, is first in pairs.
        lost = {(n-1, 0), (0, 1), (n-2, n-1)}
        j = next(i for i, pair in enumerate(pairs) if tuple(pair) not in lost)
        pairs[0], pairs[j] = pairs[j], pairs[0]
    return zip(available, pairs, strict=True)


def schedule(k, a, n):
    """Assign the intervals of the extra rows and the pairs of all rows."""
    d = 2*k - 2
    b = n - 2*k
    if b % 2:
        homes = [(0, 2*k - 1)] + [(i, i+k-1) for i in range(1, k)]
    else:
        homes = [(i, i+k) for i in range(k)]
    home = {q: i for i, hubs in enumerate(homes) for q in hubs}
    arcs = [[] for _ in range(2*k)]
    paths = [[] for _ in range(k)]

    for x in range(a):
        row = 2*k + x
        # Intersect part [lo, hi) with the blocks [qd, (q+1)d).
        lo = x*b
        hi = (x+1)*b if x+1 < a else 2*k*d
        first, last = lo//d, (hi-1)//d
        occupied = {home[q] for q in range(first, last+1)}
        assert len(occupied) == last-first+1
        free = [i for i in range(k) if i not in occupied]
        cursor = 1 if b % 2 and x % 2 == 0 else 0

        def take(length):
            nonlocal cursor
            part = [(cursor + j) % n for j in range(length)]
            cursor += length
            return part

        # The end of one part meets the start of the next.
        # Put the two partial intervals at opposite ends of this walk.
        if lo % d:
            arcs[first].append((row, take(d - lo % d + 2)))
            first += 1
        whole = range(first, hi//d)
        if x == a-1:
            whole = reversed(whole)
        for q in whole:
            arcs[q].append((row, take(d+2)))
        pairs = [take(2) for _ in free]
        for i, pair in deal(pairs, free, n):
            paths[i].append((row, pair))
        if hi % d:
            arcs[last].append((row, take(hi % d + 2)))

    for q, sectors in enumerate(arcs):
        # The interiors are the columns missed by this hub. At an odd
        # split, pair the two neighbours of zero across the split.
        holes = [arc[1:-1] for _, arc in sectors]
        pairs = []
        if len(holes[0]) % 2:
            pairs.append([holes[0].pop(), holes[1].pop(0)])
            assert pairs[0] == [n-1, 1]
        for run in holes:
            pairs.extend(run[j:j+2] for j in range(0, len(run), 2))
        free = [i for i in range(k) if i != home[q]]
        for i, pair in deal(pairs, free, n):
            paths[i].append((q, pair))
    return homes, arcs, paths


def fan(order, hub, sectors, rows, reverse):
    """Draw one hemisphere. Return its contributions at the equator."""
    n = len(order)
    side = [[hub] for _ in order]
    succ = dict(zip(order, order[1:] + order[:1]))
    for row, arc in sectors:
        assert all(succ[u] == v for u, v in zip(arc, arc[1:]))
        rows[row] = arc[::-1] if reverse else arc
        side[arc[0]].insert(0, row)
        side[arc[-1]].append(row)
        for v in arc[1:-1]:
            assert side[v] == [hub]
            side[v] = [row]
    rim = [v for v in order if hub in side[v]]
    rows[hub] = rim[::-1] if reverse else rim
    if reverse:
        for part in side:
            part.reverse()
    return side


def insert_paths(rows, top, bottom, paths):
    """Insert parallel two-edge paths between the two hemispheres."""
    outgoing = [[] for _ in top]
    incoming = [[] for _ in top]
    for row, pair in paths:
        u, v = pair
        rows[row] = pair
        outgoing[u].append(row)
        incoming[v].append(row)
    cols = [t + prev[::-1] + b + nxt for t, prev, b, nxt in
            zip(top, incoming, bottom, outgoing)]
    return rows, cols


def fans(k, a, n):
    homes, arcs, paths = schedule(k, a, n)
    seen = set()
    for i, (p, q) in enumerate(homes):
        order = list(range(n))
        if i == 0 and n % 2:
            order.insert(n-2, order.pop(0))
        rows = [None] * (2*k+a)
        top = fan(order, p, arcs[p], rows, False)
        bottom = fan(order, q, arcs[q], rows, True)
        rows, cols = insert_paths(rows, top, bottom, paths[i])
        # Only the last row can wrap past one complete turn.
        fresh = []
        for v in rows[-1]:
            if v in seen:
                cols[v].remove(len(rows)-1)
            else:
                fresh.append(v)
                seen.add(v)
        rows[-1] = fresh
        yield rows, cols


def one_extra(k, n):
    """Three central rows with two common columns and three quadrangles."""
    d = 2*k-2
    size = 2*d+2
    for i in range(k):
        p, q, x = 2*i, 2*i+1, 2*k
        u, v = i*size, (i+1)*size-1
        left = list(range(u+1, u+1+d))
        right = list(range(u+1+d, v))
        rest = list(range(u)) + list(range(v+1, n))
        rows = [None] * (2*k+1)
        rows[p] = [u] + rest + [v] + left[::-1]
        rows[x] = [u] + left + [v] + right[::-1]
        rows[q] = [u] + right + [v] + rest[::-1]
        top, bottom = [[p] for _ in range(n)], [[q] for _ in range(n)]
        # u and v see the three paths in opposite orders.
        top[u], bottom[u] = [p, x], [q]
        top[v], bottom[v] = [q, x], [p]
        for y in left:
            bottom[y] = [x]
        for y in right:
            top[y] = [x]
        paths = []
        # Foreign hubs take pairs inside the P,Q quadrangle.
        for j in range(k):
            if j != i:
                offset = 2*(i if i < j else i-1)
                start = j*size + 1 + offset
                paths.append((2*j, [start+d, start+d+1]))
                paths.append((2*j+1, [start, start+1]))
        yield insert_paths(rows, top, bottom, paths)


def layers(m, n):
    """Yield the optimal number of rotation systems for either input order."""
    if min(m, n) < 1 or m+n < 3:
        raise ValueError("need positive part sizes with sum at least three")
    if m > n:
        for rot in layers(n, m):
            yield [[(v+m) % (m+n) for v in r] for r in rot[n:] + rot[:n]]
        return

    den = 2*(m+n-2)
    k = (m*n + den-1)//den
    a = m - 2*k
    if a <= 0:
        for i in range(k):
            hubs = list(range(2*i, min(2*i+2, m)))
            rows = [[] for _ in range(m)]
            rows[hubs[0]] = list(range(m, m+n))
            if len(hubs) == 2:
                rows[hubs[1]] = rows[hubs[0]][::-1]
            yield rows + [hubs[:] for _ in range(n)]
        return

    width = 2*k + 4*k*(k-1)//a
    drawings = one_extra(k, width) if a == 1 else fans(k, a, width)
    for rows, cols in drawings:
        yield [[m+v for v in r if v < n] for r in rows] + cols[:n]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    for rotation in layers(args.m, args.n):
        print(json.dumps(rotation, separators=(",", ":")))
