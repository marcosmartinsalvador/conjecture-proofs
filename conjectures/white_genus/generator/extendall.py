"""Diamond sums and the even singleton start for the full rotation generator."""

from rotations import diamond, SIX_THREE, FOUR


def singleton_start(m):
    """Cone the Hamilton face of Kurauskas, arXiv:1612.07888, Theorem 1.1."""
    if m == 2:
        return [[3, 2, 4], [4, 2, 3], [0, 3, 1, 4], [1, 2, 0], [0, 2, 1]]
    N = 2 * m
    factors = []
    for i in range(4):
        corners = []
        for k in range(m // 4):
            t = 4 * k
            if m % 4 == 0:
                x = t + i - 1
                y = N - t + i - 1 if k else m + i - 1
                if i == 3:
                    y = N - t - 2
            else:
                x = t + [3, 0, 1, 2][i]
                y = N - t - [3, 2, 5, 4][i]
            corners.append((x % N, (x + 1) % N, y % N, (y + 1) % N))
        if m % 4 == 2:
            if i == 1:
                corners.append((m - 2, m - 1, m, m + 1))
            if i == 3:
                corners.append((m, N - 1, 0, m - 1))
        U = [a[j] for a in corners for j in (3, 1)]
        V = [a[j] for a in corners for j in (0, 2)]
        R = {u: V if j % 2 else V[::-1] for j, u in enumerate(U)}
        R.update({v: U[::-1] if j % 2 else U for j, v in enumerate(V)})
        factors.append(R)

    def after(row, v):
        j = row.index(v) + 1
        return row[j:] + row[:j]

    result = [None] * (N + 1)

    def name(v):
        return m + 1 + v // 2 if v % 2 else v // 2

    for v in range(N):
        prev, nxt = (v - 1) % N, (v + 1) % N
        parts = [R[v] for R in factors if v in R]
        assert len(parts) == 2
        if set(parts[0]) & set(parts[1]):
            # Glue the opposite quadrangles of R1 and R3 on the four shared vertices.
            face = [m - 1, 0, N - 1, m]
            u = face[face.index(v) - 1]
            row = after(parts[0], u)
            row += after(parts[1], row[0])[1:-1]
            row = after(row, prev)
        else:
            if prev not in parts[0]:
                parts.reverse()
            j = parts[1].index(nxt)
            row = parts[1][j:] + parts[1][:j] + after(parts[0], prev)
        assert row[0] == nxt and row[-1] == prev
        result[name(v)] = [m] + [name(w) for w in row]
    result[m] = [name(i) for i in reversed(range(N))]
    return result


SMALL = {
    (3, 3): [[3, 4, 5], [3, 4, 5], [3, 4, 5], [0, 1, 2], [0, 1, 2], [0, 1, 2]],
    (3, 4): [
        [4, 6, 3, 5],
        [3, 6, 5, 4],
        [6, 4, 3, 5],
        [0, 1, 2],
        [0, 1, 2],
        [2, 0, 1],
        [0, 2, 1],
    ],
    (3, 5): [
        [6, 3, 4, 7, 5],
        [7, 6, 4, 3, 5],
        [6, 7, 4, 5, 3],
        [0, 2, 1],
        [1, 2, 0],
        [1, 2, 0],
        [2, 0, 1],
        [1, 0, 2],
    ],
    (4, 5): [
        [7, 5, 8, 4, 6],
        [6, 4, 5, 7, 8],
        [7, 6, 5, 4, 8],
        [7, 8, 5, 6, 4],
        [1, 3, 0, 2],
        [2, 3, 0, 1],
        [2, 1, 0, 3],
        [1, 0, 3, 2],
        [1, 2, 0, 3],
    ],
    (5, 5): [
        [8, 9, 5, 6, 7],
        [6, 7, 8, 9, 5],
        [7, 8, 9, 5, 6],
        [7, 6, 5, 9, 8],
        [6, 5, 9, 8, 7],
        [0, 3, 1, 4, 2],
        [1, 3, 2, 4, 0],
        [2, 3, 0, 4, 1],
        [0, 3, 1, 4, 2],
        [2, 4, 1, 3, 0],
    ],
}


def add_rows(rot, s, aux):
    """Auxiliary map numbered with the s symbols first, then the rows."""
    names = dict(zip(aux[s], rot[s][::-1]))
    names.update(
        {i: (s if i == s + 1 else len(rot) + i - s - 2) for i in range(s + 1, len(aux))}
    )
    G = diamond(dict(enumerate(rot)), s, dict(enumerate(aux)), s, names)
    return [G[i] for i in range(len(G))]


def transpose(rot, s):
    p = list(range(s, len(rot))) + list(range(s))
    return [[(w - s) % len(rot) for w in rot[v]] for v in p]


def bipartite(s, k):
    """K_{s,k}, k in {3,4,5,6}. Add four vertices at a time."""
    if k == 6:
        # Start at (6,3) and add a single row at a time.
        ans = SIX_THREE
        for _ in range(s - 3):
            ans = add_rows(ans, 6, SIX_THREE)
        return transpose(ans, 6)
    b = (s - 3) % 4 + 3
    if b == 6:
        ans = transpose(bipartite(k, 6), k)
    elif b == k == 4:
        ans = FOUR
    elif b > k:
        ans = transpose(SMALL[k, b], k)
    else:
        ans = SMALL[b, k]
    if b == s:
        return ans
    ans = transpose(ans, b)
    extra = bipartite(k, 6)
    for _ in range((s - b) // 4):
        ans = add_rows(ans, k, extra)
    return transpose(ans, k)


def finish(rot, s, extra):
    if extra % 4:
        rot = add_rows(rot, s, bipartite(s, 2 + extra % 4))
    if extra >= 4:
        aug = bipartite(s, 6)
        for _ in range(extra // 4):
            rot = add_rows(rot, s, aug)
    return rot
