"""Section 11. Starting maps for the small even values of n."""

from collections import defaultdict
from oddstart import periodic, consume, shared, complete

TABLE = {
    1: (
        [
            "15a68734290",
            "145a8763290",
            "156a8734290",
            "14a56873290",
            "15a87634290",
            "15a68734290",
            "145a8763290",
        ],
        ((7, 8, 9), (4, 3, 5)),
        [
            "153 346 428 682 735",
            "143 325 452 634 766",
            "153 346 428 566 735",
            "143 325 682 735",
            "153 428 634 764",
            "153 342 682 735",
            "143 324 452 634 764",
            "153 346 428 682 735",
            "143 325 452 634 764",
        ],
    ),
    3: (
        [
            "152649387a0",
            "1432a598760",
            "124587693a0",
            "12698743a50",
            "193287645a0",
            "129873a5640",
            "14928735a60",
            "152649873a0",
        ],
        ((7, 10, 8), (2, 4, 1)),
        [
            "153 263 380 524 644",
            "142 322 432 608",
            "122 244 452 765",
            "123 260 432 508 744",
            "280 325 456 766",
            "123 406 566 645 735",
            "144 280 354 608 736",
            "153 263 524 645 735",
            "142 280 354 608 736",
        ],
    ),
}


def sparse(m, n):
    words, (symbols, owners), rules = TABLE[m % 4]
    split = 10 if m % 4 == 1 else 5
    e = (m - 7 - n + 2) // 2
    h = (m + 5) // 2
    # The short step and the longer path, separated by a sentinel.
    path = [0, 1, -1] + list(range(8, h + 1)) + list(range(m - 1, h, -1)) + [7]
    plus = [0] + list(range(3, path.index(h)))
    minus = list(range(path.index(m - 1), len(path) - 2))
    if m % 4 == 3 and n == 4:
        plus.remove(3)
    pairs = (
        list(zip(plus[: e - 1], minus[: e - 1])) + [(path.index(h), len(path) - 2)]
        if e
        else []
    )
    assert len(pairs) == e
    ext = {i: (k, sign) for k, p in enumerate(pairs) for sign, i in enumerate(p)}
    rows = []
    buckets = defaultdict(list)
    for r in range(m):

        def B(i):
            return (r + i) % m

        digits = [int(j, 16) for j in periodic(words, r)]
        row = [B(i) if i < 9 else m + i - 9 for i in digits]
        assert row[0] == B(1) and row[-1] == B(0)
        for code in periodic(rules, r).split():
            i, j, k = map(int, code)
            b = (r + i - k) % m
            buckets["core", min((r, B(i), B(j)), (b, B(j), B(i)))].append(
                (r, B(i), B(j))
            )
        mark = m + 2
        out = []
        for i, (u, v) in enumerate(zip(path, path[1:])):
            if -1 in [u, v]:
                continue
            if i in ext:
                k, sign = ext[i]
                tail = B(v if sign else u)
                if n == 4 and not sign and (tail - split) % m % 2 == 1:
                    f = 0 if m % 4 == 3 else 2
                    if k in [f, f + 1]:
                        k = 2 * f + 1 - k
                buckets["ext", k, tail].append((r, B(u), B(v)))
            else:
                if i == 0:
                    row.append(mark)
                else:
                    out.append(mark)
                mark += 1
            if v not in [1, 7]:
                out.append(B(v))
        pos = row.index(B(8)) + 1
        assert row[pos] == B(7)
        row[pos:pos] = out
        assert mark == m + n and sorted(row) == list(range(m + n))
        for u, v in zip(row, row[1:] + row[:1]):
            if max(u, v) >= m:
                buckets["mark", min(u, v), max(u, v)].append((r, u, v))
        rows.append(row)
    return rows, [(a, b) for a, b in buckets.values()] + [
        tuple(zip(owners, symbols, symbols[1:] + symbols[:1]))
    ]


def sparse_joint(rows, groups):
    from rotations import expand

    x, y, z, a = 4, 3, 5, len(rows)
    A, B = a, a + 1
    X, Z = rows[x], rows[z]
    assert X[:4] == [5, 9, B, 12] and X[-7:] == [11, 10, 7, 8, 6, A, 4]
    assert Z[:4] == [6, 10, B, 11] and Z[-6:] == [12, 8, 9, 7, A, 5]
    s = X[-8]
    p, q = expand(X[4:-8])
    rows[x] = [4, s, 11, 8, 9, 5, 6, 10, 7, B, 12] + p + [A]
    rows[z] = [12, 7, A, 5, 9, 8, 6, 10, B, 11] + Z[4:-6]
    rows.append([4, 5, 9, B, 7, 12, 8, 11, 10, 6, A] + q + [s])
    owners = (
        [a, a, x, x]
        + [a if i % 2 == 0 else x for i in range(len(X) - 12)]
        + [x, a, x, None, z, a, x, a]
    )
    assert len(owners) == len(X)
    loc = dict(zip(X, owners))

    def move(step):
        r, i, j = step
        if r == x:
            r = loc[i]
        elif r == z:
            r = {6: x, 12: a, 8: x, 5: x}.get(i, z)
        return r, i, j

    faces = [tuple(map(move, g)) for g in groups[:-1]]
    faces.append(((y, 8, 9), (z, 9, 8)))
    return complete(rows, faces, [x, z, a])


def sparse_maps(l, m, n):
    rows, groups = sparse(m, n)
    d = l - m
    split = None
    if n != 4:
        if d:
            if d != m % 4:
                raise ValueError("Only the initial and integral starts are generated")
            groups = consume(rows, groups, 1 if (m, n) == (11, 6) else 4, d)
    elif m % 4 == 1:
        assert d in (0, 1)
        if d:
            groups = sparse_joint(rows, groups)
        else:
            split = 10
    else:
        assert 0 <= d <= 3
        if d:
            groups = consume(rows, groups, 1, 1)
        if d < 2:
            split = 5
        else:
            groups = shared(rows, groups, d - 1, 5, m - 4, 5)
    return rows, groups, split
