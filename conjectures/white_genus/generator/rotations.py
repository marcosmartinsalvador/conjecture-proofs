"""Generate orientable rotations. Run with three sizes for JSON, or --test [limit]."""

import json
import sys
from pathlib import Path
from collections import defaultdict


def arcs(row):
    return zip(row, row[1:] + row[:1])


def cycles(perm):
    unseen = set(perm)
    result = []
    while unseen:
        u = next(iter(unseen))
        cycle = []
        while u in unseen:
            unseen.remove(u)
            cycle.append(u)
            u = perm[u]
        assert u == cycle[0], (perm, cycle)
        result.append(cycle)
    return result


def word(m):
    return [
        "31204",
        "14203",
        "13204",
        "14203",
        "42301",
        "12304",
        "43102",
        "31204",
        "41203",
        "31204",
        "41203",
    ] + ["31204", "41203"] * ((m - 11) // 2)


def base(m, n):
    # Symbols 0..m-1 are B, m..m+n-1 are C. A row is a cyclic list of symbols.
    h, k = m // 2, (m - n) // 2
    if k == 1:
        assert m >= 11
        h -= 1
        table = word(m)
    path = list(range(h + 1)) + list(range(m - 1, h, -1))
    bare = list(range(1, k + 1)) + list(range(h + 1, h + 1 + k))
    marks = [i for i in range(m) if i not in bare]
    assert len(marks) == n
    sign = {i: m + j for j, i in enumerate(marks)}
    switch = {(3 + 2 * j) % m for j in range(h)} if k % 2 and k > 1 else set()
    rows = []
    # Each entry in a bucket identifies an occurrence by (row, tail, head).
    buckets = defaultdict(list)
    for r in range(m):
        row = []
        for i, a in enumerate(path):
            u, v = (a + r) % m, (path[(i + 1) % m] + r) % m
            row.append(u)
            if k == 1 and h < i <= h + 5:
                digit = int(table[(3 - u) % m][i - h - 1])
                i = h + 1 + digit
            if i in sign:
                c = sign[i]
                row.append(c)
                buckets[c, u].append((r, u, c))
                buckets[c, v].append((r, c, v))
            else:
                j = bare.index(i)
                if j in (0, 1) and u in switch:
                    j = 1 - j
                buckets[j % k, u if j < k else v].append((r, u, v))
        rows.append(row)
    return rows, [(a, b) for a, b in buckets.values()]


def expand(seq):
    """Expand one slot into two paths on a block of length 1 mod 4."""
    assert len(seq) % 4 == 1
    front, back, second = [], [], []
    for t in range(0, len(seq) - 1, 4):
        a, b, c, d = seq[t : t + 4]
        front += [a, d]
        back += [c, b]
        second += [c, d, a, b]
    return front + seq[-1:] + back[::-1], second + seq[-1:]


def add_one(rows, pairs, split):
    """Rewrite rows X and optionally Y, and add W."""
    x, y, w = 0, 1, len(rows)
    old = rows[x]
    if split:
        # X = 7 0 1 2 3 [4] 5 6, Y has segment 7 2 1 3.
        z, a, b, c = old[:4]
        u, v, t = old[-3:]
        p, q = expand(old[4:-3])
        rows[x] = [z, a, t, b, u, v, c] + p
        i = rows[y].index(t)
        rot = rows[y][i:] + rows[y][:i]
        assert rot[:4] == [t, b, a, c]
        rows[y] = [t, a, b, c] + rot[4:]
        rows.append([t, z] + q + [u, b, a, c, v])
        move_y = {(t, b): x, (b, a): w, (a, c): w}
        move_x = {(a, b): y, (b, c): y, (v, t): w, (t, z): w, (old[-4], u): w}
    else:
        z = old[0]
        p, q = expand(old[1:])
        rows[x] = [z] + p
        rows.append([z] + q)
        move_y = {}
        move_x = {(old[-1], z): w}
    for edge in zip(q, q[1:]):
        move_x[edge] = w

    def change(occ):
        r, u, v = occ
        if r == x:
            r = move_x.get((u, v), x)
        elif r == y:
            r = move_y.get((u, v), y)
        return r, u, v

    pairs = [(change(a), change(b)) for a, b in pairs]
    used = {arc for pair in pairs for arc in pair}
    free = {
        (u, v): r for r in (x, y, w) for u, v in arcs(rows[r]) if (r, u, v) not in used
    }
    for (u, v), r in free.items():
        if u < v:
            pairs.append(((r, u, v), (free[v, u], v, u)))
    return pairs


def extend(rot, row_id, count):
    """Repeat the two-row extension at the same row. Each step adds two vertices."""
    for _ in range(count):
        i, j = len(rot), len(rot) + 1
        row = rot[row_id]
        rot.extend([row[:], row[::-1]])
        for t, u in enumerate(row):
            a = rot[u].index(row_id)
            rot[u][a : a + 1] = [row_id, j, i] if t % 2 else [i, j, row_id]
    return rot


# K_{4,t} plus the two diagonals from 0 to d and 2d, d=t/2-1.
# The last vertex is the one cut out at the final sum.
CAPS = {
    6: [
        [2, 6, 9, 8, 4, 7],
        [8, 9, 7, 6],
        [0, 7, 9, 8, 6],
        [8, 9, 6, 7],
        [0, 8, 6, 9, 7],
        [8, 7, 9, 6],
        [0, 2, 1, 3, 4, 5],
        [0, 4, 5, 3, 1, 2],
        [0, 1, 2, 3, 5, 4],
        [5, 4, 3, 2, 1, 0],
    ],
    8: [
        [3, 8, 6, 10, 11, 9],
        [8, 9, 11, 10],
        [8, 10, 11, 9],
        [0, 9, 11, 10, 8],
        [8, 10, 11, 9],
        [8, 10, 9, 11],
        [0, 8, 11, 9, 10],
        [8, 9, 11, 10],
        [0, 3, 2, 7, 4, 1, 5, 6],
        [0, 1, 4, 5, 6, 7, 2, 3],
        [0, 6, 5, 1, 2, 3, 4, 7],
        [7, 6, 5, 4, 3, 2, 1, 0],
    ],
}
FOUR = [[4, 5, 6, 7], [7, 6, 5, 4]] * 2 + [[0, 1, 2, 3], [3, 2, 1, 0]] * 2


def diamond(g, a, h, b, mapping):
    """Delete centers a,b and concatenate rotations at identified neighbors."""
    neighbors = set(g[a])
    assert [mapping[i] for i in h[b]] == g[a][::-1]
    result = {i: list(row) for i, row in g.items() if i != a}
    for v, row in h.items():
        if v == b:
            continue
        u = mapping[v]
        if u in neighbors:
            j = result[u].index(a)
            k = row.index(b)
            result[u][j : j + 1] = [mapping[q] for q in row[k + 1 :] + row[:k]]
        else:
            assert u not in result
            result[u] = [mapping[q] for q in row]
    return result


def single(l, m):
    """Reduce n=1 to n=3 by replacing a row with three."""
    if m == 1:
        return [[1] + list(range(2, l + 2)), [0] + list(range(l + 1, 1, -1))] + [
            [0, 1] for _ in range(l)
        ]
    if m == 3:
        # Translate 0,1,3,2 on Z/4. The step of length 2 occurs twice.
        rows = [[(r + x) % 4 for x in [0, 1, 3, 2]] for r in range(4)]
        links = [{} for _ in range(4)]
        for r in range(4):
            for i, j in [(0, 2), (1, 3)]:
                u, v = rows[r][i : i + 2]
                t = (v - rows[0][j]) % 4
                if 3 in (u, v) and v not in links[u]:
                    links[u][4 + t], links[u][v] = v, 4 + r
                    links[v][4 + r], links[v][u] = u, 4 + t
                else:
                    links[u][4 + t], links[v][4 + r] = 4 + r, 4 + t
        rot = [cycles(p)[0] for p in links] + rows
        if l % 2:
            rot = [[v for v in x if v != 7] for x in rot[:7]]
        return extend(rot, 4, (l - 3) // 2)
    s = m + 1
    old = rotations(m - 2 + (l - m) % 2, m - 2, 3)
    # Choose the three marked symbols in cyclic order with odd last gap.
    for a in range(s, len(old)):
        row = old[a]
        for j, v in enumerate(row):
            if v < m - 2:
                continue
            order = row[j:] + row[:j]
            _, b, c = [i for i, u in enumerate(order) if u >= m - 2]
            gaps = (b - 1, c - b - 1, s - c - 1)
            if min(gaps) > 0 and gaps[2] % 2:
                break
        else:
            continue
        break
    else:
        raise AssertionError("no separated triple")
    t = 6 if gaps[0] % 2 else 8
    d = t // 2 - 1
    cap = dict(enumerate(CAPS[t]))
    for slot, gap in zip([1, d + 1, 2 * d + 1], gaps):
        for _ in range((gap - 1) // 2):
            end = len(cap)
            ids = dict(zip(FOUR[0], cap[slot][::-1]))
            ids.update({1: slot, 2: end, 3: end + 1})
            cap = diamond(cap, slot, dict(enumerate(FOUR)), 0, ids)
    rot = insert_cap(old, m, a, order, b, c, cap, t + 3)
    return extend(rot, s, (l - m) // 2)


def insert_cap(old, m, a, order, b, c, cap, center):
    d = 2 if center == 9 else 3
    # Keep only the edges from order[0] to the old B part.
    removed = {order[b], order[c]}
    g = {
        v: [
            u
            for u in r
            if not (v in removed and u < m - 2 or u in removed and v < m - 2)
        ]
        for v, r in enumerate(old)
    }
    g[a] = order
    names = [a] + list(range(len(old), len(old) + len(cap) - len(order) - 2))
    ids = dict(zip(sorted(set(cap) - set(cap[center]) - {center}), names))
    # The cyclic starting point may have moved during inflation.
    k = cap[center].index(0)
    cap[center] = cap[center][k + 1 :] + cap[center][: k + 1]
    ids.update(zip(cap[center], order[::-1]))
    assert [ids[x] for x in (0, d, 2 * d)] == [order[0], order[b], order[c]]
    g = diamond(g, a, cap, center, ids)
    p = list(range(len(g)))
    p[order[0]], p[m] = m, order[0]
    rot = [[p[u] for u in g[p[v]]] for v in range(len(g))]
    return rot


SIX_THREE = [
    [8, 7, 6],
    [8, 6, 7],
    [8, 7, 6],
    [8, 6, 7],
    [8, 7, 6],
    [8, 6, 7],
    [0, 1, 4, 5, 2, 3],
    [5, 4, 3, 2, 1, 0],
    [0, 3, 4, 1, 2, 5],
]
SEED_663 = [
    [6, 10, 7, 14, 11, 13, 9, 8, 12],
    [6, 12, 14, 9, 7, 10, 8, 13, 11],
    [6, 14, 12, 7, 11, 8, 9, 10, 13],
    [6, 11, 7, 9, 13, 10, 12, 8, 14],
    [6, 9, 14, 7, 13, 8, 11, 12, 10],
    [6, 13, 7, 12, 11, 14, 8, 10, 9],
    [0, 12, 1, 11, 3, 14, 2, 13, 5, 9, 4, 10],
    [0, 10, 1, 9, 3, 11, 2, 12, 5, 13, 4, 14],
    [0, 9, 2, 11, 4, 13, 1, 10, 5, 14, 3, 12],
    [0, 3, 7, 1, 4, 6, 5, 2, 8],
    [1, 7, 0, 6, 4, 3, 2, 5, 8],
    [2, 7, 3, 6, 1, 0, 5, 4, 8],
    [3, 4, 5, 7, 2, 1, 6, 0, 8],
    [4, 7, 5, 6, 2, 3, 0, 1, 8],
    [5, 0, 7, 4, 1, 2, 6, 3, 8],
]
SEED_641 = [
    [4, 6, 7, 9, 5, 8, 10],
    [4, 9, 10, 8, 5, 6, 7],
    [4, 5, 8, 10, 9, 7, 6],
    [4, 7, 6, 5, 9, 10, 8],
    [0, 10, 9, 1, 7, 3, 8, 5, 2, 6],
    [0, 3, 1, 2, 4],
    [0, 4, 2, 1, 3],
    [0, 3, 4, 1, 2],
    [0, 4, 3, 2, 1],
    [0, 2, 1, 4, 3],
    [0, 1, 2, 3, 4],
]


SEED_ROWS_65 = [
    [0, 3, 6, 2, 7, 4, 8, 1, 9, 5, 10],
    [1, 4, 7, 3, 9, 2, 8, 5, 6, 0, 10],
    [2, 5, 8, 0, 7, 1, 6, 4, 9, 3, 10],
    [3, 0, 8, 4, 6, 5, 7, 2, 9, 1, 10],
    [4, 1, 7, 5, 9, 0, 6, 3, 8, 2, 10],
    [5, 2, 6, 1, 8, 3, 7, 0, 9, 4, 10],
]


def close_even(m, n):
    """For n=m-1 or m-3, every bare slot is self-inverse."""
    h = m // 2
    if (m, n) == (6, 5):
        rows = SEED_ROWS_65
        reverse = {(u, v): r for r, row in enumerate(rows) for u, v in arcs(row)}
        return rows, [
            ((r, u, v), (reverse[v, u], v, u)) for (u, v), r in reverse.items() if u < v
        ]
    if n == m - 1:
        path = [0, h - 2, h - 1] + list(range(1, h - 2)) + list(range(m - 1, h - 1, -1))
    else:
        path = [0] + list(range(h - 2, 0, -1)) + list(range(h + 1, m)) + [h - 1, h]
    rows = []
    buckets = defaultdict(list)
    for r in range(m):
        row = []
        c = m
        for i, (a, b) in enumerate(arcs(path)):
            u, v = (a + r) % m, (b + r) % m
            row.append(u)
            if (v - u) % m == h:
                buckets[-i - 1, min(u, v)].append((r, u, v))
            else:
                row.append(c)
                buckets[c, u].append((r, u, c))
                buckets[c, v].append((r, c, v))
                c += 1
        assert c == m + n
        rows.append(row)
    return rows, [(a, b) for a, b in buckets.values()]


def even_pairs(m, n):
    """Section 7. A quadrangular system on m rows, m = 2 mod 4."""
    if n in (m - 1, m - 3):
        return close_even(m, n)
    h = m // 2
    k = (m - n - 3) // 2
    path = list(range(h)) + [h + 1] + list(range(m - 1, h + 1, -1)) + [h]
    assert len(path) == m and 1 <= k <= h - 3
    # Matched signed positions in order, first unit steps and then a step of size 2.
    plus = list(range(h - 1 - k, h - 1)) + [h - 1]
    minus = list(range(h + 1, h + 1 + k)) + [m - 2]
    marks = [i for i in range(m - 1) if i not in plus + minus]
    assert len(marks) == n
    buckets = defaultdict(list)
    rows = []
    for r in range(m):
        row = []
        for i, z in enumerate(path):
            u, v = (z + r) % m, (path[(i + 1) % m] + r) % m
            row.append(u)
            if i in marks:
                c = m + marks.index(i)
                row.append(c)
                buckets[c, u].append((r, u, c))
                buckets[c, v].append((r, c, v))
            elif i == m - 1:
                buckets[-1, min(u, v)].append((r, u, v))
            else:
                j = (plus if i in plus else minus).index(i)
                if i in plus and k % 2 == 0 and j < 2 and u % 2 == 0:
                    j = 1 - j
                buckets[j, u if i in plus else v].append((r, u, v))
        rows.append(row)
    return rows, [(a, b) for a, b in buckets.values()]


def multiple_four(m, n):
    """Section 8. Only the closing mark has a disconnected link."""
    h, k = m // 2, (m - n - 1) // 2
    assert h % 2 == 0 and 0 <= k <= h - 2
    if k == 1:
        path = [0, 1] + list(range(h, m)) + list(range(h - 1, 1, -1))
        plus, minus, half = [3], [h + 2], h + 1
    else:
        path = [0, 1] + list(range(h + 1, m)) + list(range(h, 1, -1))
        plus, minus, half = list(range(2, 2 + k)), list(range(h + 1, h + 1 + k)), 1
    marks = [i for i in range(m) if i not in plus + minus + [half]]
    assert len(marks) == n
    rows = []
    buckets = defaultdict(list)
    for r in range(m):
        row = []
        for i, (a, b) in enumerate(arcs(path)):
            u, v = (a + r) % m, (b + r) % m
            row.append(u)
            if i == half:
                buckets[-1, min(u, v)].append((r, u, v))
            elif i in marks:
                if k == 1 and i in (2, 4) and u % 2 == 0:
                    i = 6 - i
                c = m + marks.index(i)
                row.append(c)
                buckets[c, u].append((r, u, c))
                buckets[c, v].append((r, c, v))
            else:
                j = (plus if i in plus else minus).index(i)
                if i in plus and k % 2 and k >= 3 and j < 2 and u % 2 == 0:
                    j = 1 - j
                buckets[j, u if i in plus else v].append((r, u, v))
        rows.append(row)
    return rows, [(a, b) for a, b in buckets.values()]


def repair(rows, pairs, d):
    """Remove a split at local 1 while adding d rows. Return all face groups."""
    x, y, w, z = 0, 1, len(rows), len(rows) + 1
    old = rows[x][-2:] + rows[x][:-2]
    s = len(old)
    a, b, c, e, f, g = old[:6]
    j = rows[y].index(b)
    rot = rows[y][j:] + rows[y][:j]
    assert rot[:4] == [b, f, e, a]
    if d == 1:
        p, q = expand(old[6:])
        rows[x] = [a, b, f, g] + p + [c, e]
        rows.append([a, e, f, g, b, c] + q)
        steps_q = set(zip(q, q[1:]))
        owner = (
            [x, w, x, w, w, x]
            + [w if edge in steps_q else x for edge in zip(old[6:], old[7:])]
            + [w]
        )
        y_moves = {b: x}
        extra = [((y, b, f), (x, f, g), (w, g, b))]
    else:
        assert d == 2 and s % 2 == 1
        rows[x] = [a, f, e, b, c] + old[:4:-1]
        rows[y] = [b, e, f, a] + rot[4:]
        rows.extend([[a] + old[5:] + [c, b, f, e], old])
        owner = [z, x, z, y] + [w if i % 2 else z for i in range(4, s)]
        y_moves = {b: w, f: w, e: w}
        extra = []
    x_moves = dict(zip(old, owner))

    def move(step):
        r, u, v = step
        return (x_moves[u] if r == x else y_moves.get(u, y) if r == y else r, u, v)

    groups = [(move(i), move(j)) for i, j in pairs] + extra
    used = {arc for group in groups for arc in group}
    free = {
        (u, v): r
        for r in [x, y] + list(range(w, w + d))
        for u, v in arcs(rows[r])
        if (r, u, v) not in used
    }
    for (u, v), r in free.items():
        if u < v:
            groups.append(((r, u, v), (free[v, u], v, u)))
    return groups


def even_base(m, n):
    if (m, n) == (6, 3):
        return [r[:] for r in SEED_663]
    assert m % 4 == 2 and n % 2 == 1 and 3 <= n < m
    rows, pairs = even_pairs(m, n)
    return assemble(rows, pairs, m, n, None)


def even_single(m):
    """The missing base l = m+2 for n=1, m divisible by 4."""
    if m == 4:
        return [r[:] for r in SEED_641]
    old = even_base(m - 2, 3)
    s = m + 1
    # Use any original row. Arrange its marks in cyclic order.
    order = old[s]
    j = next(i for i, v in enumerate(order) if v >= m - 2)
    order = order[j:] + order[:j]
    _, b, c = [i for i, u in enumerate(order) if u >= m - 2]
    gaps = (b - 1, c - b - 1, s - c - 1)
    assert min(gaps) > 0
    cap = dict(enumerate(extend([r[:] for r in CAPS[6]], 6, 1)))
    for slot, gap in zip([1, 3, 5], gaps):
        for _ in range(gap - 1):
            ids = dict(zip(SIX_THREE[6], cap[slot][::-1]))
            ids.update({7: slot, 8: len(cap)})
            cap = diamond(cap, slot, dict(enumerate(SIX_THREE)), 6, ids)
    return insert_cap(old, m, s, order, b, c, cap, 9)


def both_even(m, n):
    """Section 12. Quadrangular start when both smaller parts are even."""
    h = m // 2
    j = (m - n - 2) // 2
    path = list(range(m)) if m == n else list(range(h)) + list(range(m - 1, h - 1, -1))
    buckets = defaultdict(list)
    rows = []
    for r in range(m):
        row = []
        c = m
        for i, (a, b) in enumerate(arcs(path)):
            u, v = (a + r) % m, (b + r) % m
            row.append(u)
            if j >= 0 and i % h == h - 1:
                if j % 2:
                    buckets["half", u if i < h else v].append((r, u, v))
                else:
                    buckets["half", i, min(u, v)].append((r, u, v))
            elif i % h < j:
                buckets["unit", i % h, u if i < h else v].append((r, u, v))
            else:
                row.append(c)
                buckets["mark", c, u].append((r, u, c))
                buckets["mark", c, v].append((r, c, v))
                c += 1
        assert c == m + n
        rows.append(row)
    return assemble(rows, [(a, b) for a, b in buckets.values()], m, n, None)


def small_even(m, n):
    """Section 11 exceptions for odd m."""
    return (
        n == 2
        and m < 11
        or n == 4
        and m < (21 if m % 4 == 1 else 15)
        or n == 6
        and m == 7
    )


def rotations(l, m, n):
    """Number vertices B, C, A in order, starting at 0."""
    from extendall import finish, singleton_start

    if not l >= m >= n >= 1:
        raise ValueError("Expected l >= m >= n >= 1")
    s = m + n
    if m % 2 == 0:
        d = 0
        if n % 2 == 0:
            rot = both_even(m, n)
        elif n == 1:
            if m % 4 == 0 and l >= m + 2:
                rot = even_single(m)
                d = 2
            else:
                rot = singleton_start(m)
        elif m % 4 == 2:
            rot = even_base(m, n)
        else:
            d = min(2, l - m)
            if d == 1 and s % 4 == 1:
                d = 0
            rows, pairs = multiple_four(m, n)
            if d:
                pairs = repair(rows, pairs, d)
            rot = assemble(rows, pairs, m, n, None if d else s - 1)
        return finish(rot, s, l - m - d)
    if n % 2 == 0:
        d = min(m % 4, l - m)
        if n % 4 == 2 and d < m % 4 and m != 3:
            d = 0
        if small_even(m, n):
            data = json.loads(Path(__file__).with_name("small_even.json").read_text())
            rot = data[f"{m+d},{m},{n}"]
        else:
            from oddstart import construct

            rot = construct(m + d, m, n)
        return finish(rot, s, l - m - d)
    if n == 1:
        return single(l, m)
    step = (l - m) % 2
    count = (l - m) // 2
    if n == m - 2 and m < 11:
        seeds = json.loads(Path(__file__).with_name("seeds.json").read_text())
        return extend(seeds[f"{m+step},{m}"], s, count)
    rows, pairs = base(m, n)
    split = (m - n) % 4 == 2
    if step:
        pairs = add_one(rows, pairs, split)
        split = False
    assert len(rows) == m + step
    return extend(assemble(rows, pairs, m, n, 2 if split else None), s, count)


def assemble(rows, pairs, m, n, split):
    s = m + n
    assert {a for pair in pairs for a in pair} == {
        (i, u, v) for i, row in enumerate(rows) for u, v in arcs(row)
    }
    links = [{} for _ in range(s)]
    for group in pairs:
        if len(group) == 3:
            for i, (r, u, v) in enumerate(group):
                t, a, b = group[(i + 1) % 3]
                assert a == v
                links[v][s + r] = s + t
            continue
        (r, u, v), (t, b, a) = group
        assert (u, v) == (a, b)
        # Insert a diagonal the first time this B-C pair occurs.
        if (u < m) != (v < m) and v not in links[u]:
            links[v][s + r], links[v][u] = u, s + t
            links[u][s + t], links[u][v] = v, s + r
        else:
            links[v][s + r], links[u][s + t] = s + t, s + r
    result = []
    for u, link in enumerate(links):
        parts = cycles(link)
        assert len(parts) == 1 + (u == split), (u, parts)
        result.append(sum(parts, []))
    return result + rows


def check(l, m, n, rotation):
    """Check only the final cyclic lists, independently of all construction data."""
    size = l + m + n
    assert len(rotation) == size
    succ = {}
    for start, end in [(0, m), (m, m + n), (m + n, size)]:
        expected = set(range(size)) - set(range(start, end))
        for i in range(start, end):
            row = rotation[i]
            assert len(row) == len(expected) and set(row) == expected
            for j, u in enumerate(row):
                succ[row[j - 1], i] = (i, u)
    edges = len(succ) // 2
    faces = 0
    for first in list(succ):
        if first not in succ:
            continue
        dart = first
        while True:
            dart = succ.pop(dart)
            if dart == first:
                break
        faces += 1
    g = ((l - 2) * (m + n - 2) + 3) // 4
    assert size - edges + faces == 2 - 2 * g, (l, m, n, edges, faces, g)
    return g


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so that verification is enabled.")
    if sys.argv[1] == "--test":
        limit = int(sys.argv[2]) if len(sys.argv) > 2 else 25
        count = 0
        for m in range(1, limit + 1):
            for n in range(1, m + 1):
                for l in range(m, m + 5):
                    check(l, m, n, rotations(l, m, n))
                    count += 1
        print(f"Checked {count} rotations through m = {limit}.")
    else:
        l, m, n = map(int, sys.argv[1:])
        rot = rotations(l, m, n)
        check(l, m, n, rot)
        print(json.dumps(rot))
