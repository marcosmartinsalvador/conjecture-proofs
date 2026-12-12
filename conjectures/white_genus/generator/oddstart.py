"""Starting maps for odd m and even n. See Section 9 of PROOF.md."""

from collections import defaultdict

# Each digit below 7 is a residue offset. The others name marks.
# Then come the triple (symbols, row indices), and the bare pair rules.
# In each list repeat the last two entries.
TABLE = {
    (1, 2): (
        [
            "0392817456",
            "0821743956",
            "0174285396",
            "0827549136",
            "0734185296",
            "0349281756",
            "0854173296",
        ],
        ((5, 6, 7), (0, 1, 2)),
        [
            "031 453",
            "211 435",
            "011 423",
            "132 362 544",
            "344 413 526",
            "031 342 564",
            "324 413 546",
        ],
    ),
    (3, 2): (
        [
            "07395b1824a6",
            "07495b2831a6",
            "07291b5834a6",
            "07394b1852a6",
            "07395b1824a6",
            "07493b1852a6",
            "07295b3814a6",
        ],
        ((5, 6, 8), (2, 4, 3)),
        ["241", "314", "", "", "", "524", "142"],
    ),
    (1, 0): (
        [
            "07395a1842b6",
            "07495a2813b6",
            "07291a5843b6",
            "07394a1825b6",
            "07395a1842b6",
            "07493a1852b6",
            "07295a3814b6",
        ],
        ((5, 8, 6), (3, 4, 2)),
        ["423", "132", "", "", "", "524", "142"],
    ),
    (3, 0): (
        [
            "0174382596",
            "0385274196",
            "0821437596",
            "0192854376",
            "0729513486",
            "0418273956",
            "0374952186",
            "0174382956",
        ],
        ((5, 7, 6), (4, 3, 2)),
        [
            "011 251 436",
            "032 415 524",
            "142 211",
            "011 541",
            "341 514",
            "041 413 563",
            "031 214 523",
            "014 436 563",
            "032 211 523",
            "011 436 563",
        ],
    ),
}


def periodic(L, r):
    return L[r] if r < len(L) else L[-2 + (r - len(L)) % 2]


def outside(m, t):
    """From offset 6 to 0 with t marks. Give a pair index for each bare step."""
    e = (m - 6 - t) // 2
    assert e >= 0 and e % 2 == 0 and 2 * e + t == m - 6
    if e == 0:
        return list(range(6, m + 1)), {}
    if t == 3:
        h = (m + 7) // 2
        path = [6] + list(range(m - 2, h - 1, -1)) + list(range(7, h)) + [m - 1, m]
        pairs = {i + 1: i for i in range(e)}
        pairs.update({i + e + 1: i for i in range(e - 1)})
        pairs[2 * e + 1] = e - 1
        return path, pairs
    assert t >= 5
    d = (m - 1) // 2
    a = 6 + (e - 1 if t == 5 else e)
    path = (
        list(range(6, a + 1))
        + list(range(a + d, a, -1))
        + list(range(a + d + 1, m + 1))
    )
    if t == 5:
        path[e + 1], path[e + 2] = path[e + 2], path[e + 1]
    pairs = {}
    for sign in [1, -1]:
        slots = [i for i, (u, v) in enumerate(zip(path, path[1:])) if v - u == sign]
        assert len(slots) >= e
        pairs.update({i: j for j, i in enumerate(slots[:e])})
    return path, pairs


def start(m, n):
    words, (symbols, owners), rules = TABLE[m % 4, n % 4]
    t = len(words[0]) - 7
    path, bare = outside(m, n - t)
    rows = []
    buckets = defaultdict(list)
    for r in range(m):

        def B(i):
            return (r + i) % m

        digits = [int(a, 12) for a in periodic(words, r)]
        row = [B(i) if i < 7 else m + i - 7 for i in digits]
        for code in periodic(rules, r).split():
            i, j, k = map(int, code)
            b = (r + i - k) % m
            buckets["core", min((r, B(i), B(j)), (b, B(j), B(i)))].append(
                (r, B(i), B(j))
            )
        mark = m + t
        for i, (a, b) in enumerate(zip(path, path[1:])):
            if i in bare:
                buckets["outside", bare[i], B(min(a, b))].append((r, B(a), B(b)))
            else:
                row.append(mark)
                mark += 1
            if b != m:
                row.append(B(b))
        assert mark == m + n and sorted(row) == list(range(m + n))
        for u, v in zip(row, row[1:] + row[:1]):
            if max(u, v) >= m:
                buckets["mark", min(u, v), max(u, v)].append((r, u, v))
        rows.append(row)
    triple = tuple(zip(owners, symbols, symbols[1:] + symbols[:1]))
    return rows, [(a, b) for a, b in buckets.values()] + [triple]


def consume(rows, groups, x, count):
    """Replace the triple by pairs and add either one or three rows."""
    from rotations import expand

    triple = groups[-1]
    j = next(j for j, step in enumerate(triple) if step[0] == x)
    _, u, v = triple[j]
    _, w, _ = triple[j - 1]
    i = rows[x].index(u)
    old = rows[x][i:] + rows[x][:i]
    assert old[1] == v
    a = len(rows)
    if count == 1:
        k = old.index(w)
        assert k % 2 == 0
        contracted = old[:k] + old[k + 1 :]
        p, q = expand(contracted[1:])
        rows[x] = [u] + p
        rows.append([u] + q)
        owner = {z: (a if i % 2 else x) for i, z in enumerate(contracted)}
        owner[w] = a
        i = rows[a].index(old[k - 1])
        rows[a].insert(i + 1, w)
    else:
        k = old.index(w)
        assert count == 3 and k % 4 == 3 and len(old) % 4 == 1
        b, c = a + 1, a + 2
        owner = {u: x, v: a, w: c}

        def four(seq, order):
            I, J, K, L = order
            owner.update({z: (J if i % 2 == 0 else I) for i, z in enumerate(seq[:-1])})
            owner[seq[-1]] = L
            blocks = range(0, len(seq) - 1, 4)
            last = seq[-1:]
            return {
                I: seq,
                J: last + [seq[i + j] for i in reversed(blocks) for j in (0, 1, 2, 3)],
                K: [seq[i + j] for i in blocks for j in (3, 0)]
                + last
                + [seq[i + j] for i in reversed(blocks) for j in (2, 1)],
                L: [seq[i + j] for i in blocks for j in (1, 0, 3, 2)] + last,
            }

        h = four(old[2:k], (a, x, c, b))
        t = four(old[k + 1 :], (c, b, x, a))
        rows[x] = [u, v] + t[x] + h[x]
        rows.extend(
            [
                [u, w, v] + h[a] + t[a],
                [u] + t[b] + [v] + h[b] + [w],
                [u] + h[c] + [v, w] + t[c],
            ]
        )
    # The placeholder u->v remembers the path in the old triple.
    assert rows[x][:2] == [u, v]
    rows[x].insert(1, w)

    def move(step):
        r, i, j = step
        return (owner[i] if r == x else r, i, j)

    pairs = [(move(i), move(j)) for i, j in groups[:-1]]
    pairs.extend([((x, u, w), triple[j - 1]), ((x, w, v), triple[(j + 1) % 3])])
    return complete(rows, pairs, [x] + list(range(a, a + count)))


def shared(rows, groups, count, x=0, y=2, symbol=4):
    """Section 10. Repair the split using two rows with a common step."""
    from rotations import expand

    a, b = len(rows), len(rows) + 1
    i = rows[x].index(symbol)
    old = rows[x][i:] + rows[x][:i]
    u, v, h, j, k, t = old[:6]
    assert rows[y][(rows[y].index(u) + 1) % len(old)] == v
    s = len(old)
    if count == 1:
        p, q = expand(old[6:])
        rows[x] = [u, v, k, t, h, j] + q
        rows.append([u, v, h, t] + p + [j, k])
        owner = [a, a] + [x if i % 2 == 0 else a for i in range(2, s)]
        extra = [((y, u, v), (x, v, k), (a, k, u))]
    else:
        assert count == 2
        flip = [i for l in range(2, s - 1, 2) for i in [old[l + 1], old[l]]]
        rows[x] = [u, v] + flip + old[-1:]
        rows.extend([[u, old[-1]] + flip[::-1] + [v], old])
        owner = [b, b] + [a if i % 2 == 0 else b for i in range(2, s - 1)] + [x]
        extra = []

    def changed(step):
        r, i, j = step
        if r == x:
            r = owner[old.index(i)]
        elif r == y and i == u:
            r = x
        return r, i, j

    faces = [tuple(map(changed, g)) for g in groups] + extra
    return complete(rows, faces, [x, y] + list(range(a, a + count)))


def joint(rows, groups):
    """Remove a triple and join two cycles at the first mark simultaneously."""
    from rotations import expand

    x, y, z, a = 3, 4, 2, len(rows)
    A, B, C, D, E = range(a, a + 5)
    X, Y = rows[x], rows[y]
    assert X[:12] == [3, A, 6, C, 7, D, 4, B, 5, 8, E, 9 % a]
    assert Y[:11] == [4, A, 7, C, 9 % a, D, 5, B, 8, 6, E]
    p, q = expand(X[12:])
    rows[x] = [3, 5, B, 8, A, 6, E, 9 % a, C, 7, D, 4] + q
    rows[y] = [4, A, 8, 7, C, 9 % a, D, B, 5, 6, E] + Y[11:]
    rows.append([3, A, 7, 8, E, 6, C, 9 % a] + p + [4, B, D, 5])
    owners = [a, x, a, x, x, x, a, y, None, a, x, a] + [
        x if i % 2 == 0 else a for i in range(len(X) - 12)
    ]
    loc = dict(zip(X, owners))

    def changed(step):
        r, i, j = step
        if r == x:
            r = loc[i]
        elif r == y:
            if i in (A, D):
                r = a
            elif i in (5, B):
                r = x
        return r, i, j

    faces = [tuple(map(changed, g)) for g in groups[:-1]]
    faces.append(((z, 6, 5), (y, 5, 6)))
    return complete(rows, faces, [x, y, a])


def complete(rows, faces, active):
    used = {occ for face in faces for occ in face}
    free = defaultdict(list)
    for r in active:
        for i, j in zip(rows[r], rows[r][1:] + rows[r][:1]):
            if (r, i, j) not in used:
                free[i, j].append(r)
    for (i, j), R in free.items():
        assert len(R) == 1
        if i < j:
            faces.append(((R[0], i, j), (free[j, i][0], j, i)))
    return faces


def maps(l, m, n):
    if n in (2, 4) or (n == 6 and m % 4 == 3):
        from sparse import sparse_maps

        return sparse_maps(l, m, n)
    rows, groups = start(m, n)
    d = l - m
    split = None
    if n % 4 == 2:
        if d:
            if d != m % 4:
                raise ValueError("Only the initial and integral starts are generated")
            groups = consume(rows, groups, 1 if m % 4 == 1 else 2, d)
    elif m % 4 == 1:
        assert d in (0, 1)
        if d:
            groups = joint(rows, groups)
        else:
            split = m
    else:
        assert 0 <= d <= 3
        if d:
            groups = consume(rows, groups, 4, 1)
        if d < 2:
            split = 4
        else:
            groups = shared(rows, groups, d - 1)
    return rows, groups, split


def construct(l, m, n):
    from rotations import assemble

    rows, groups, split = maps(l, m, n)
    return assemble(rows, groups, m, n, split)
