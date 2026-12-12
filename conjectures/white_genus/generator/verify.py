"""Finite checks for PROOF.md. No third-party packages."""

from collections import Counter
import json
import sys
from pathlib import Path

from rotations import (
    CAPS,
    FOUR,
    SIX_THREE,
    SEED_641,
    SEED_663,
    check,
    even_pairs,
    multiple_four,
    repair,
    add_one,
    base,
    rotations,
    word,
    small_even,
)


def face_lengths(rot, parts, diagonals=()):
    """Trace by list lookup using predecessor order, independently of check()."""
    group = [i for i, n in enumerate(parts) for _ in range(n)]
    assert len(rot) == len(group)
    darts = {(i, j) for i, x in enumerate(group) for j, y in enumerate(group) if x != y}
    for i, j in diagonals:
        darts.update([(i, j), (j, i)])
    assert Counter((i, j) for i, row in enumerate(rot) for j in row) == Counter(darts)
    lengths = []
    while darts:
        a, b = darts.pop()
        u, v = b, rot[b][rot[b].index(a) - 1]
        k = 1
        while (u, v) != (a, b):
            darts.remove((u, v))
            u, v = v, rot[v][rot[v].index(u) - 1]
            k += 1
        lengths.append(k)
    return Counter(lengths)


def certificates():
    seeds = json.loads(Path(__file__).with_name("seeds.json").read_text())
    for i, (l, m, f) in enumerate(
        [(5, 5, 34), (6, 5, 39), (7, 7, 76), (8, 7, 83), (9, 9, 134), (10, 9, 143)]
    ):
        rot = seeds[f"{l},{m}"]
        n = m - 2
        sizes = face_lengths(rot, [m, n, l])
        assert sum(sizes.values()) == f
        assert l + m + n - l * (m + n) - m * n + f == 2 - 2 * (
            ((l - 2) * (m + n - 2) + 3) // 4
        )
        if i < 2:
            row = rot[8 + i]
            assert all(x < 5 or y < 5 for x, y in zip(row, row[1:] + row[:1]))
    for t in (6, 8):
        d = t // 2 - 1
        assert CAPS[t][-1] == list(reversed(range(t)))
        hist = face_lengths(CAPS[t], [t, 4], [(0, d), (0, 2 * d)])
        assert hist == {3: 4, 4: 2 * t - 2}
    assert face_lengths(FOUR, [4, 4]) == {4: 8}


def orbits(d):
    assert set(d.values()) == set(d)
    unseen = set(d)
    parts = []
    while unseen:
        u = min(unseen)
        part = []
        while u in unseen:
            unseen.remove(u)
            part.append(u)
            u = d[u]
        parts.append(part)
    return parts


def narrow_gap():
    # m=11 covers the shortest tail. m=13 also includes both interior
    # five-letter windows. Longer alternating tails give the same windows.
    all_pairs = set()
    for m in (11, 13, 15):
        T = word(m)
        assert len(T) == m and T == word(11)[:7] + ["31204", "41203"] * ((m - 7) // 2)
        assert all(sorted(w) == list("01234") and w[3] == "0" for w in T)
        windows = {"".join(T[(j + i) % m][i] for i in range(5)) for j in range(m)}
        assert windows == set("12304 13204 14302 31204 34201 41203 42103".split())
        for u in range(m):
            x, y = T[(2 - u) % m], T[(3 - u) % m]
            all_pairs.add((x, y))
            d = {i: x.index(a) + 1 for i, a in enumerate(y)}
            d[5] = 0
            before = orbits(d)
            d[5], d[3] = d[3], d[5]
            after = orbits(d)
            assert len(before) == (1 if u == 2 else 2)
            assert len(after) == (2 if u == 2 else 1)
            if u == 2:
                assert not any(5 in p and 0 in p for p in after)
    assert len(all_pairs) == 9


def links(rows, pairs, m):
    """Test pairing, diagonal coverage, and the uncut links."""
    s = len(rows[0])
    assert all(sorted(r) == list(range(s)) for r in rows)
    perm = [{} for _ in range(s)]
    steps = {(a, u, v) for a, r in enumerate(rows) for u, v in zip(r, r[1:] + r[:1])}
    covered = set()
    for face in pairs:
        assert len(face) in (2, 3) and len({r for r, u, v in face}) == len(face)
        for i, (a, u, v) in enumerate(face):
            b, y, x = face[i - 1]
            assert x == u
            steps.remove((a, u, v))
            perm[u][a] = b
            if len(face) == 2:
                covered.add((u, v))
    assert not steps
    assert {(i, j) for i in range(m) for j in range(m, s)} <= covered
    return [orbits(p) for p in perm]


def local_checks():
    count = 0
    for m in range(3, 44, 2):
        for n in range(3, m + 1, 2):
            if m - n == 2 and m < 11:
                continue
            R, P = base(m, n)
            L = links(R, P, m)
            split = (m - n) % 4 == 2
            assert [i for i, p in enumerate(L) if len(p) != 1] == ([2] if split else [])
            if split:
                assert len(L[2]) == 2 and 1 not in L[2][0]
                assert R[1][-1:] + R[1][:3] == [R[0][-1], R[0][2], R[0][1], R[0][3]]
            P = add_one(R, P, split)
            assert all(len(p) == 1 for p in links(R, P, m))
            count += 1
    print(f"Checked links before and after the one-row construction for {count} pairs.")


def even_starts():
    assert face_lengths(SIX_THREE, [6, 3]) == {4: 9}
    assert sum(face_lengths(SEED_641, [4, 1, 6]).values()) == 19
    assert sum(face_lengths(SEED_663, [6, 3, 6]).values()) == 45
    count = 0
    for m in range(4, 69, 4):
        check(m + 2, m, 1, rotations(m + 2, m, 1))
        count += 1
    for m in range(6, 71, 4):
        for n in range(3, m, 2):
            if m > 6 or n == 5:
                R, P = even_pairs(m, n)
                assert all(len(p) == 1 for p in links(R, P, m))
            check(m, m, n, rotations(m, m, n))
            count += 1
    print(f"Checked {count} even starting maps.")


def multiples():
    count = 0
    for m in range(4, 49, 4):
        for n in range(3, m, 2):
            R, P = multiple_four(m, n)
            L = links(R, P, m)
            assert all(len(p) == 1 for p in L[:-1])
            assert sorted(sorted(p) for p in L[-1]) == [
                list(range(i, m, 2)) for i in (0, 1)
            ]
            for d in [0, 2] + ([1] if n % 4 == 3 else []):
                if d:
                    changed = R[:]
                    faces = repair(changed, P, d)
                    assert sum(len(f) == 3 for f in faces) == (d == 1)
                    assert all(len(p) == 1 for p in links(changed, faces, m))
                check(m + d, m, n, rotations(m + d, m, n))
                count += 1
    print(f"Checked {count} starting maps for m divisible by four.")


def odd_starts():
    from oddstart import maps

    count = 0
    seeds = json.loads(Path(__file__).with_name("small_even.json").read_text())
    for m in range(3, 44, 2):
        for n in range(2, m, 2):
            if small_even(m, n):
                for d in (range(1 + m % 4) if n == 4 or m == 3 else [0, m % 4]):
                    rot = seeds.pop(f"{m+d},{m},{n}")
                    g = check(m + d, m, n, rot)
                    sizes = face_lengths(rot, [m, n, m + d])
                    assert (
                        sum(sizes.values())
                        == 2 - 2 * g - (2 * m + n + d) + (m + d) * (m + n) + m * n
                    )
                continue
            for d in ([0, m % 4] if n % 4 else range(1 + m % 4)):
                R, P, split = maps(m + d, m, n)
                L = links(R, P, m)
                assert [i for i, p in enumerate(L) if len(p) > 1] == (
                    [split] if split is not None else []
                )
                if split is not None:
                    left, right = L[split]
                    x, y = (3, 4) if m % 4 == 1 else (0, 2)
                    if n == 4:
                        x, y = (4, 5) if m % 4 == 1 else (5, m - 4)
                    assert (x in left) != (y in left)
                assert sum(len(f) == 3 for f in P) == (d in (0, 2))
                check(m + d, m, n, rotations(m + d, m, n))
                count += 1
    assert not seeds
    print(
        f"Checked 28 finite certificates and {count} odd middle part starting maps with even n."
    )


def periodic_checks():
    """Test the displacements and suppression used in Sections 9 to 11."""
    from oddstart import start
    from sparse import sparse

    expected = {
        (1, 10): [(4, 2), (1, 3), (-2, 4)],
        (3, 10): [(4, 2), (4, -2), (1, 1), (4, 2), (-2, -2)],
        (1, 12): [(4, 2), (4, -2), (1, 1), (-2, -2), (4, 2)],
        (3, 12): [(1, 3)] * 3,
        (1, 2): [(-2, -2), (1, 3)],
        (3, 2): [(4, -2), (-5, 3)],
    }
    for (a, n), rules in expected.items():

        def mark_links(m):
            R, P = (sparse if n == 2 else start)(m, n)
            links(R, P, m)
            D = [{} for _ in rules]
            for group in P:
                for j, (r, u, _) in enumerate(group):
                    if m <= u < m + len(rules):
                        D[u - m][r] = group[j - 1][0]
            return D

        for m in (40 + a + 4, 72 + a):
            for d, short, rule in zip(mark_links(m), mark_links(m - 4), rules):
                assert all(d[i] - i == rule[1 - i % 2] for i in range(14, m - 8))
                deleted = {20, 22, 25, 27} if rule == (-5, 3) else set(range(18, 22))
                keep = [i for i in range(m) if i not in deleted]
                if rule == (-5, 3):
                    keep = [
                        i + (4 if i >= (25 if i % 2 else 20) else 0)
                        for i in range(m - 4)
                    ]
                assert set(keep) == set(d) - deleted
                for i, r in enumerate(keep):
                    t = d[r]
                    while t in deleted:
                        t = d[t]
                    assert keep[short[i]] == t
                assert len(orbits(d)) == len(orbits(short))
    print("Checked the periodic increments and four-row suppressions.")


def extensions():
    from extendall import bipartite

    for s in range(3, 27):
        for k in range(3, 7):
            hist = face_lengths(bipartite(s, k), [s, k])
            assert s + k - s * k + sum(hist.values()) == 2 - 2 * (
                ((s - 2) * (k - 2) + 3) // 4
            )
    for m in range(2, 69, 2):
        check(m, m, 1, rotations(m, m, 1))
    for l, m, n in [
        (82, 37, 2),
        (96, 49, 4),
        (77, 51, 6),
        (93, 55, 8),
        (115, 77, 12),
        (102, 56, 35),
        (129, 59, 46),
        (110, 50, 24),
        (127, 67, 65),
        (122, 74, 1),
    ]:
        rot = rotations(l, m, n)
        g = check(l, m, n, rot)
        f = sum(face_lengths(rot, [m, n, l]).values())
        assert l + m + n - l * (m + n) - m * n + f == 2 - 2 * g
    print(
        "Checked bipartite extensions, even singleton starts and ten larger rotations."
    )


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so that verification is enabled.")
    periodic_checks()
    extensions()
    certificates()
    narrow_gap()
    local_checks()
    even_starts()
    multiples()
    odd_starts()
    for m in range(2, 43, 2):
        for n in range(2, m + 1, 2):
            check(m, m, n, rotations(m, m, n))
    for l, m, n in [
        (3, 3, 1),
        (4, 3, 1),
        (22, 7, 1),
        (28, 19, 1),
        (32, 13, 11),
        (39, 25, 9),
        (68, 17, 7),
        (34, 32, 1),
        (42, 42, 37),
    ]:
        sizes = face_lengths(rotations(l, m, n), [m, n, l])
        assert l + m + n - l * (m + n) - m * n + sum(sizes.values()) == 2 - 2 * (
            ((l - 2) * (m + n - 2) + 3) // 4
        )
    print("Checked the finite maps, the word, and nine additional face counts.")
