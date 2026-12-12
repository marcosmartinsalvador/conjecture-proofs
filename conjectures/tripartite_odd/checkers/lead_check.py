#!/usr/bin/env python3
"""Independent check of the proof in ../PROOF.md, written for its review.

Written from the text of PROOF.md alone. It reads the two data files
(../programs/seeds.json, ../programs/blocks.json) and imports none of the author's
programs.

  python3 lead_check.py            parts 1 to 5 (about a minute)
  python3 lead_check.py --assembly also part 6: sections 6, 7 and the transfer lemma of
                                   section 4, carried out in exact signed arithmetic

Parts
  1  finite lemma of section 2 (seeds.json)
  2  section 3 (longer walks) and section 5 (packets are uniform), lengths 9 to 19
  3  second finite lemma of section 8 (blocks.json)
  4  section 8 end to end: tables for the three tests of section 1, and for the smaller
     cases the splitting of section 1 down to real cycles, checked edge by edge
  5  section 9: the necessary test (3) and the two boundary families, checked edge by edge
  6  sections 4, 6 and 7 on examples (signed counts; the true size bound cannot be run)
"""
import json
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction
from pathlib import Path

sys.setrecursionlimit(100000)
HERE = Path(__file__).resolve().parent.parent / "programs"
SEEDS = json.loads((HERE / "seeds.json").read_text())
BLOCKS = json.loads((HERE / "blocks.json").read_text())


def part(t):
    return t // 4


def dec(code):
    return [int(ch, 16) for ch in code]


def key(a, b):
    return (a, b) if a < b else (b, a)


PAIRS = [(u, v) for u in range(12) for v in range(u + 1, 12) if part(u) != part(v)]
PIDX = {e: i for i, e in enumerate(PAIRS)}
assert len(PAIRS) == 48


def is_turning(w, S):
    n = len(w)
    for i in range(n):
        a, g, c = w[i - 1], w[i], w[(i + 1) % n]
        if part(a) == part(g) or part(c) == part(g):
            return False
        if S[g][a] == S[g][c]:
            return False
    return True


def vec(w):
    v = [0] * 48
    for i in range(len(w)):
        v[PIDX[key(w[i], w[(i + 1) % len(w)])]] += 1
    return v


def eps(S, g, x):
    return 1 if S[g][x] == "0" else -1


def rank_of(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rk = 0
    for j in range(len(rows[0])):
        piv = next((i for i in range(rk, len(rows)) if rows[i][j] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        p = rows[rk][j]
        rows[rk] = [x / p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][j] != 0:
                q = rows[i][j]
                rows[i] = [x - q * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def det_inverse(M):
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    det = Fraction(1)
    for j in range(n):
        piv = next((i for i in range(j, n) if A[i][j] != 0), None)
        if piv is None:
            return Fraction(0), None
        if piv != j:
            A[j], A[piv] = A[piv], A[j]
            det = -det
        p = A[j][j]
        det *= p
        A[j] = [x / p for x in A[j]]
        for i in range(n):
            if i != j and A[i][j] != 0:
                q = A[i][j]
                A[i] = [x - q * y for x, y in zip(A[i], A[j])]
    return det, [row[n:] for row in A]


def equations(k, S):
    """The 17 equations of V_k (section 2)."""
    rows = []
    for g in range(12):
        r = [0] * 48
        for x in range(12):
            if part(x) != part(g):
                r[PIDX[key(g, x)]] = eps(S, g, x)
        rows.append(r)
    for a in range(4):
        r = [0] * 48
        for x in range(4, 8):
            r[PIDX[key(a, x)]] = 1
        for x in range(8, 12):
            r[PIDX[key(a, x)]] = -1
        rows.append(r)
    r = [0] * 48
    for (u, v), i in PIDX.items():
        pp = {part(u), part(v)}
        if pp == {1, 2}:
            r[i] = 1
        elif pp == {0, 1}:
            r[i] = -(2 * k - 1)
    rows.append(r)
    return rows


def components(vertices, edges):
    par = {v: v for v in vertices}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for a, b in edges:
        par[find(a)] = find(b)
    return len({find(v) for v in vertices})


def square_through(x, other):
    """Section 3: the square of consecutive pairs assigned to type x on the pair with part `other`."""
    i = x % 4
    x0 = 4 * part(x) + (i // 2) * 2
    y0 = 4 * other + (0 if i % 2 == 0 else 2)
    return [x0, y0, x0 + 1, y0 + 1]


def insert(w, p, sq, laps, S):
    """Insert `laps` laps of the cyclic square sq at position p of w (section 3)."""
    g = w[p]
    i = sq.index(g)
    n1, opp, n2 = sq[(i + 1) % 4], sq[(i + 2) % 4], sq[(i + 3) % 4]
    prev = w[p - 1]
    if S[g][n1] == S[g][prev]:
        n1, n2 = n2, n1
    assert S[g][n1] != S[g][prev]
    return w[:p + 1] + [n1, opp, n2, g] * laps + w[p + 1:]


def normalise(w, s0):
    """Rotate so that the single visit to part s0 is first and the next part is s0+1."""
    pos = [i for i, t in enumerate(w) if part(t) == s0]
    assert len(pos) == 1
    w = w[pos[0]:] + w[:pos[0]]
    if part(w[1]) != (s0 + 1) % 3:
        w = [w[0]] + w[1:][::-1]
    assert part(w[1]) == (s0 + 1) % 3
    return w


def extend_pure(w, s0, laps, rule, S):
    w = normalise(w, s0)
    if laps == 0:
        return w
    if rule == "first":
        return insert(w, 1, square_through(w[1], (s0 + 2) % 3), laps, S)
    return insert(w, len(w) - 1, square_through(w[-1], (s0 + 1) % 3), laps, S)


def occ_lift(w):
    cnt = Counter()
    out = []
    for t in w:
        out.append((t, cnt[t]))
        cnt[t] += 1
    return out


def lkey(a, b):
    return (a, b) if a <= b else (b, a)


def lvec(word, mult=1, acc=None):
    acc = Counter() if acc is None else acc
    n = len(word)
    for i in range(n):
        acc[lkey(word[i], word[(i + 1) % n])] += mult
    return acc


def verify_decomposition(sizes, L, cycles, partof):
    """Every cycle is a simple L-cycle of the complete tripartite graph; every edge is used once."""
    seen = Counter()
    verts = [set(), set(), set()]
    for c in cycles:
        assert len(c) == L and len(set(c)) == L
        for i in range(L):
            a, b = c[i], c[(i + 1) % L]
            assert partof(a) != partof(b)
            seen[frozenset((a, b))] += 1
            verts[partof(a)].add(a)
    assert [len(v) for v in verts] == list(sizes), ([len(v) for v in verts], sizes)
    r, s, t = sizes
    assert len(seen) == r * s + r * t + s * t and set(seen.values()) == {1}
    return True


# ---------------------------------------------------------------- part 1
def part1():
    S = SEEDS["sign"]
    assert len(S) == 12 and all(len(x) == 12 and set(x) <= {"0", "1"} for x in S)
    for g in range(12):
        others = [p for p in range(3) if p != part(g)]
        for p in others:
            assert S[g][4 * p] != S[g][4 * p + 1] and S[g][4 * p + 2] != S[g][4 * p + 3]
        assert S[g][4 * others[0]] != S[g][4 * others[1]]
    # squares: the four products of consecutive pairs on each pair of parts
    listed = [{frozenset(dec(q)) for q in grp} for grp in SEEDS["squares"]]
    for P, Q in ((1, 2), (2, 0), (0, 1)):
        want = set()
        edges = set()
        for i in (0, 2):
            for j in (0, 2):
                sq = [4 * P + i, 4 * Q + j, 4 * P + i + 1, 4 * Q + j + 1]
                assert is_turning(sq, S)
                want.add(frozenset(sq))
                edges |= {key(sq[a], sq[(a + 1) % 4]) for a in range(4)}
        assert len(edges) == 16 and want in listed
    for grp in SEEDS["squares"]:
        for q in grp:
            assert is_turning(dec(q), S)
    out = {}
    for k0 in (4, 5):
        d = SEEDS[str(k0)]
        L = 2 * k0 + 1
        # uniform tables
        for s0 in range(3):
            tab = d["uniform"][s0]
            assert sum(tab.values()) == 64
            tot = [0] * 48
            for code, mult in tab.items():
                w = dec(code)
                assert len(w) == L and is_turning(w, S)
                assert sum(1 for t in w if part(t) == s0) == 1
                for i, x in enumerate(vec(w)):
                    tot[i] += mult * x
            for (u, v), i in PIDX.items():
                want = 4 if s0 in (part(u), part(v)) else 4 * (2 * k0 - 1)
                assert tot[i] == want
        # rank and the unit minor
        assert rank_of(equations(k0, S)) == 17
        basis = [dec(c) for c in d["basis"]]
        rows = d["rows"]
        assert len(basis) == 31 and len(set(rows)) == 31 and all(0 <= x < 48 for x in rows)
        assert all(c in d["uniform"][0] for c in d["basis"])
        eqs = equations(k0, S)
        for w in basis:
            v = vec(w)
            assert all(sum(a * b for a, b in zip(e, v)) == 0 for e in eqs)
        M = [[vec(w)[r] for w in basis] for r in rows]
        det, inv = det_inverse(M)
        assert det == -1, det
        assert all(x.denominator == 1 for row in inv for x in row)
        colsum = max(sum(abs(inv[j][i]) for j in range(31)) for i in range(31))
        assert colsum <= 77
        # links of the 31 walks
        for u in range(12):
            nb = [x for x in range(12) if part(x) != part(u)]
            edges = []
            for w in basis:
                for i, g in enumerate(w):
                    if g == u:
                        edges.append((w[i - 1], w[(i + 1) % len(w)]))
            assert components(nb, edges) == (2 if u < 4 else 1), u
        # marked walks
        seqY = [0, 1, 2, 0, 2] + [1, 2] * (k0 - 2)
        seqZ = [0, 2, 1, 0, 1] + [2, 1] * (k0 - 2)
        for lst, seq in zip(d["mixed"], (seqY, seqZ)):
            marks = set()
            for code in lst:
                w = dec(code)
                assert [part(t) for t in w] == seq and is_turning(w, S)
                marks.add(w[3])
            assert marks == {0, 1, 2, 3}
        out[k0] = (int(det), int(colsum))
    print(f"1. Finite lemma of section 2: sign array, squares, the three tables of 64 walks at lengths 9 and 11,")
    print(f"   rank 17, minors {out[4][0]} and {out[5][0]}, inverse norms {out[4][1]} and {out[5][1]}, links (1 component at B and C types,")
    print(f"   2 at A types), marked walks Y and Z for every A type: all as stated.")


# ---------------------------------------------------------------- part 2
def extended_tables(k):
    S = SEEDS["sign"]
    k0 = 4 if k % 2 == 0 else 5
    laps = (k - k0) // 2
    d = SEEDS[str(k0)]
    tabs = {}
    for s0 in range(3):
        for rule in ("first", "last"):
            tabs[(s0, rule)] = [(extend_pure(dec(c), s0, laps, rule, S), mult) for c, mult in d["uniform"][s0].items()]
    return tabs


def part2(kmax=9):
    S = SEEDS["sign"]
    for k in range(4, kmax + 1):
        L = 2 * k + 1
        m = k + 1
        tabs = extended_tables(k)
        for (s0, rule), tab in tabs.items():
            tot = [0] * 48
            for w, mult in tab:
                assert len(w) == L and is_turning(w, S)
                assert sum(1 for t in w if part(t) == s0) == 1
                assert max(Counter(w).values()) <= k
                for i, x in enumerate(vec(w)):
                    tot[i] += mult * x
            for (u, v), i in PIDX.items():
                assert tot[i] == (4 if s0 in (part(u), part(v)) else 4 * (2 * k - 1))
            # the packet of section 5, word by word
            acc = Counter()
            for w, mult in tab:
                lw = occ_lift(w)
                for i in range(m):
                    for j in range(m):
                        sh = (i, j, (i + j) % m)
                        word = [(t, (c + sh[part(t)]) % m) for t, c in lw]
                        assert len(set(word)) == L
                        lvec(word, mult, acc)
            assert len(acc) == 3 * (4 * m) ** 2
            for (a, b), val in acc.items():
                want = 4 if s0 in (part(a[0]), part(b[0])) else 4 * (2 * k - 1)
                assert val == want
        # links in the union of the two pure A tables: still 1 component (B, C) and 2 (A)
        for u in range(12):
            nb = [x for x in range(12) if part(x) != part(u)]
            edges = []
            for rule in ("first", "last"):
                for w, _ in tabs[(0, rule)]:
                    for i, g in enumerate(w):
                        if g == u:
                            edges.append((w[i - 1], w[(i + 1) % len(w)]))
            assert components(nb, edges) == (2 if u < 4 else 1)
    print(f"2. Sections 3 and 5, lengths 9 to {2 * kmax + 1}: both insertion rules give turning walks with one visit to")
    print(f"   the single part; every packet (64 m^2 words on m = k+1 clones, enumerated word by word) has 4 on each")
    print(f"   label edge at the single part and 4(2k-1) on the others; links stay connected as claimed.")


# ---------------------------------------------------------------- part 3
def needed_profiles():
    out = set()
    for total in (9, 11):
        for p in range(1, total):
            for q in range(1, total):
                u = total - p - q
                if u >= 1 and (min(q, u) == 1 or p >= q >= u):
                    out.add((p, q, u))
    return out


def block_table(prof):
    name = "".join(str(x) for x in prof)
    alt = name == "443"
    S = BLOCKS["alternative"]["sign"] if alt else BLOCKS["sign"]
    SQ = BLOCKS["alternative"]["squares"] if alt else BLOCKS["squares"]
    rows = []
    for entry in BLOCKS["tables"][name]:
        code, suffix = entry.split(".")
        rows.append((dec(code), [int(ch) for ch in suffix]))
    return S, [[dec(q) for q in grp] for grp in SQ], rows


def part3():
    need = needed_profiles()
    assert len(need) == 38
    assert set(BLOCKS["tables"]) == {"".join(str(x) for x in p) for p in need}
    pairparts = ({1, 2}, {0, 2}, {0, 1})          # BC, AC, AB
    for arr in (BLOCKS, BLOCKS["alternative"]):
        S = arr["sign"]
        for idx, grp in enumerate(arr["squares"]):
            edges = set()
            for q in grp:
                sq = dec(q)
                assert len(sq) == 4 and is_turning(sq, S)
                assert {part(t) for t in sq} == pairparts[idx]
                edges |= {key(sq[a], sq[(a + 1) % 4]) for a in range(4)}
            assert len(grp) == 4 and len(edges) == 16
    for prof in sorted(need):
        S, SQ, rows = block_table(prof)
        total = sum(prof)
        assert len(rows) == 16
        tot = [0] * 48
        use = [Counter(), Counter(), Counter()]
        for w, sqi in rows:
            assert len(w) == total and is_turning(w, S)
            assert max(Counter(w).values()) <= (1 if total == 9 else 2)
            for i, x in enumerate(vec(w)):
                tot[i] += x
            for idx in range(3):
                assert set(SQ[idx][sqi[idx]]) & set(w)
                use[idx][sqi[idx]] += 1
        for idx in range(3):
            assert sorted(use[idx].items()) == [(0, 4), (1, 4), (2, 4), (3, 4)]
        for (u, v), i in PIDX.items():
            idx = pairparts.index({part(u), part(v)})
            assert tot[i] == prof[idx], (prof, u, v)
    print("3. Second finite lemma (section 8): exactly the 38 profiles; each table has 16 turning walks with the")
    print("   stated count on every type edge, at most 1 (length 9) or 2 (length 11) visits to a type, four turning")
    print("   squares per pair of parts covering its 16 edges, each assigned to four walks that it meets.")


# ---------------------------------------------------------------- part 4
def profiles(a, b, c, L):
    n = (a * b + a * c + b * c) // L
    d = L - 3
    if n == 1:
        return [(b * c, a * c, a * b)]
    X, Y, Z = b * c - n, a * c - n, a * b - n
    rows = [[1, 1, 1] for _ in range(n)]
    cap = [d] * n
    i = 0
    for col, amount in ((1, Y), (2, Z)):
        while amount > 0:
            take = min(d, amount)
            rows[i][col] += take
            cap[i] -= take
            amount -= take
            i += 1
    assert i <= n
    for j in range(n):
        take = min(cap[j], X)
        rows[j][0] += take
        X -= take
    assert X == 0
    return [tuple(r) for r in rows]


def reduce_profile(prof):
    p = list(prof)
    subs = [0, 0, 0]
    while sum(p) > 11:
        i = max(range(3), key=lambda j: p[j])
        assert p[i] >= 5
        p[i] -= 4
        subs[i] += 1
    return tuple(p), subs


def theorem2_words(a, b, c, L, m):
    """Words on labels (actual part, index 0..3, clone) for parts g(a,b,c), g = 4m."""
    k = (L - 1) // 2
    assert m >= max(1, (k - 1) // 2)
    profs = profiles(a, b, c, L)
    assert all(sum(p) == L and min(p) >= 1 for p in profs)
    assert tuple(sum(p[i] for p in profs) for i in range(3)) == (b * c, a * c, a * b)
    if len(profs) > 1:
        assert all(min(p[1], p[2]) == 1 for p in profs)
    words = []
    for prof in profs:
        red, subs = reduce_profile(prof)
        order = sorted(range(3), key=lambda j: -red[j]) if len(profs) == 1 else [0, 1, 2]
        tprof = tuple(red[j] for j in order)
        tsubs = [subs[j] for j in order]
        S, SQ, rows = block_table(tprof)
        for w, sqi in rows:
            w = list(w)
            for idx in range(3):
                for _ in range(tsubs[idx]):
                    sq = SQ[idx][sqi[idx]]
                    p = next(i for i, t in enumerate(w) if t in sq)
                    w = insert(w, p, sq, 1, S)
            assert len(w) == L and is_turning(w, S)
            assert max(Counter(w).values()) <= m
            lw = occ_lift(w)
            for i in range(m):
                for j in range(m):
                    sh = (i, j, (i + j) % m)
                    words.append([(order[part(t)], t % 4, (cl + sh[part(t)]) % m) for t, cl in lw])
    return words


def edge_colour(edges, d):
    """Split a d-regular bipartite multigraph (list of (left, right)) into d perfect matchings."""
    colour = [None] * len(edges)
    at = defaultdict(list)
    for e, (l, r) in enumerate(edges):
        at[l].append(e)
    lefts = list(at)
    for round_ in range(d):
        match_r = {}

        def try_(l, seen):
            for e in at[l]:
                if colour[e] is not None:
                    continue
                r = edges[e][1]
                if r in seen:
                    continue
                seen.add(r)
                if r not in match_r or try_(edges[match_r[r]][0], seen):
                    match_r[r] = e
                    return True
            return False
        for l in lefts:
            assert try_(l, set())
        assert len(match_r) == len(lefts)
        for e in match_r.values():
            colour[e] = round_
    assert all(x is not None for x in colour)
    return colour


def split_all(words, weight):
    """Section 1: split every group into single vertices. Returns the words on vertices."""
    words = [list(w) for w in words]
    for g in list(weight):
        d = weight[g]
        if d == 1:
            continue
        visits = [(wi, p) for wi, w in enumerate(words) for p, x in enumerate(w) if x == g]
        nb = [(words[wi][p - 1], words[wi][(p + 1) % len(words[wi])]) for wi, p in visits]
        adj = defaultdict(set)
        for u, v in nb:
            adj[u].add(v)
            adj[v].add(u)
        col = {}
        for s0 in adj:
            if s0 in col:
                continue
            col[s0] = 0
            dq = deque([s0])
            while dq:
                x = dq.popleft()
                for y in adj[x]:
                    if y not in col:
                        col[y] = 1 - col[x]
                        dq.append(y)
                    else:
                        assert col[y] != col[x], "link is not bipartite"
        deg = Counter()
        for u, v in nb:
            deg[u] += 1
            deg[v] += 1
        assert all(deg[u] == d * weight[u] for u in deg)
        used = Counter()
        edges = []
        for u, v in nb:
            if col[u] == 1:
                u, v = v, u
            edges.append(((u, used[u] // d), (v, used[v] // d)))
            used[u] += 1
            used[v] += 1
        colours = edge_colour(edges, d)
        for (wi, p), cidx in zip(visits, colours):
            words[wi][p] = (g, "v", cidx)
        del weight[g]
        for i in range(d):
            weight[(g, "v", i)] = 1
    return words


def label_part(x):
    while isinstance(x[0], tuple):
        x = x[0]
    return x[0]


def part4(amax=6, split_limit=260):
    tested = split = 0
    for L in range(9, 23, 2):
        k = (L - 1) // 2
        mmin = max(1, (k - 1) // 2)
        for m in (mmin, mmin + 1):
            g = 4 * m
            for a in range(1, amax + 1):
                for b in range(a, 2 * k * a + 1):
                    for c in range(b, 2 * k * a + 1):
                        if (a * b + a * c + b * c) % L or c * (a + b) > 2 * k * a * b:
                            continue
                        n = (a * b + a * c + b * c) // L
                        if n * 16 * m * m > 6000:
                            continue
                        words = theorem2_words(a, b, c, L, m)
                        sizes = (a, b, c)
                        assert len(words) == n * 16 * m * m
                        acc = Counter()
                        for w in words:
                            assert len(set(w)) == L
                            lvec(w, 1, acc)
                        assert len(acc) == 3 * g * g
                        for (x, y), val in acc.items():
                            assert x[0] != y[0] and val == sizes[x[0]] * sizes[y[0]]
                        tested += 1
                        if g * (a + b + c) <= split_limit and m == mmin:
                            weight = {(p, i, cl): sizes[p] for p in range(3) for i in range(4) for cl in range(m)}
                            cyc = split_all(words, weight)
                            verify_decomposition((g * a, g * b, g * c), L, cyc, label_part)
                            split += 1
    print(f"4. Section 8 end to end: {tested} cases (lengths 9 to 21, two values of m) pass the three tests of section 1")
    print(f"   exactly; {split} of them were split down to single vertices and checked edge by edge as decompositions")
    print(f"   of K_(r,s,t) into simple cycles (links two-coloured from scratch, not from the sign array).")


# ---------------------------------------------------------------- part 5
def boundary_one(k, r):
    d = 2 * k - 1
    cycles = []
    for i in range(d):
        base = [(0, 0)]
        for j in range(k):
            base += [(1, (i + j) % d), (2, (i - j) % d)]
        for x in range(r):
            for y in range(r):
                sh = (x, y, (x + y) % r)
                cycles.append([(p, idx, sh[p]) for p, idx in base])
    return cycles


def boundary_two(k, r):
    b = 1 if k % 2 else 2
    h = (k - b) // 2
    base = []                      # (cycle as list of (part, index)), index in Z_r for A, B; C0 index free
    if b == 1:
        for i in range(r):
            for j in range(r):
                base.append([(0, i), (1, j), (2, (0, (i + j) % r))])
        offs = list(range(1, h + 1))
    else:
        half = r // 2
        starter = ["02436", "13726", "12504", "03517"]
        for cyc in starter:
            for x in range(half):
                for y in range(half):
                    sh = (x, y, (x + y) % half)
                    out = []
                    for ch in cyc:
                        v = int(ch)
                        if v < 2:
                            out.append((0, v * half + sh[0]))
                        elif v < 4:
                            out.append((1, (v - 2) * half + sh[1]))
                        else:
                            out.append((2, (0, (v - 4) * half + sh[2])))
                    base.append(out)
        offs = [e for e in range(1, r) if e != half][:h]
    assert len(offs) == h and len(base) == r * r
    cycles = []
    for cyc in base:
        n = len(cyc)
        pos = [i for i in range(n) if {cyc[i][0], cyc[(i + 1) % n][0]} == {0, 1}]
        assert len(pos) == 1
        i0 = pos[0]
        if cyc[i0][0] == 1:          # edge B -> A: start at the A end and walk round to B
            path = cyc[i0 + 1:] + cyc[:i0 + 1]
        else:                         # edge A -> B
            path = (cyc[i0 + 1:] + cyc[:i0 + 1])[::-1]
        assert path[0][0] == 0 and path[-1][0] == 1
        i, j = path[0][1], path[-1][1]
        for l in range(1, h + 1):
            e = offs[l - 1]
            path += [(2, (2 * l - 1, (i + j) % r)), (0, (i + e) % r), (2, (2 * l, (i + j) % r)), (1, (j + e) % r)]
        cycles.append(path)
    return cycles


def part5():
    # the example for test (3): (2,2,8) at length 9
    r, s, t, L = 2, 2, 8, 9
    N = (r * s + r * t + s * t) // L
    assert (r * s + r * t + s * t) % L == 0 and t * (r + s) <= 8 * r * s and s + t > 2 * N
    n1 = n2 = 0
    for k in range(4, 10):
        L = 2 * k + 1
        for r in range(1, 5):
            verify_decomposition((r, (2 * k - 1) * r, (2 * k - 1) * r), L, boundary_one(k, r), lambda v: v[0])
            n1 += 1
        for r in range((k + 2) // 2, (k + 2) // 2 + 5):
            if k % 2 == 0 and r % 2:
                continue
            verify_decomposition((r, r, k * r), L, boundary_two(k, r), lambda v: v[0])
            n2 += 1
    print(f"5. Section 9: (2,2,8) at length 9 passes (1) and fails (3); the family s = t = (2k-1)r checked edge by edge")
    print(f"   in {n1} cases and the family r = s, t = kr in {n2} cases (lengths 9 to 19, from the smallest allowed r).")


# ---------------------------------------------------------------- part 6
class Assembly:
    def __init__(self, k):
        self.k = k
        self.S = SEEDS["sign"]
        self.k0 = 4 if k % 2 == 0 else 5
        self.laps = (k - self.k0) // 2
        self.m = k + 1
        self.g = 4 * self.m
        self.H = 64 * self.m * self.m
        self.L = 2 * k + 1
        d = SEEDS[str(self.k0)]
        self.tabs = extended_tables(k)
        self.basis = [dec(c) for c in d["basis"]]
        self.rows = d["rows"]
        M = [[vec(w)[r] for w in self.basis] for r in self.rows]
        _, inv = det_inverse(M)
        self.inv = [[int(x) for x in row] for row in inv]
        self.Y, self.Z = {}, {}
        for lst, store in zip(d["mixed"], (self.Y, self.Z)):
            for code in lst:
                w = dec(code)
                last = len(w) - 1
                other = 1 if part(w[last]) == 2 else 2
                if self.laps:
                    w = insert(w, last, square_through(w[last], other), self.laps, self.S)
                assert len(w) == self.L and is_turning(w, self.S)
                store[w[3]] = w
        self.labels = [(t, c) for t in range(12) for c in range(self.m)]
        # witnesses for the links (union of the two pure A tables)
        self.wit = {}
        for rule in ("first", "last"):
            for w, _ in self.tabs[(0, rule)]:
                for p, u in enumerate(w):
                    a, c = w[p - 1], w[(p + 1) % len(w)]
                    self.wit.setdefault((u, a, c), (w, p))
                    self.wit.setdefault((u, c, a), (w[::-1], len(w) - 1 - p))

    def packet(self, s0):
        k = self.k
        out = Counter()
        for i, x in enumerate(self.labels):
            for y in self.labels[i + 1:]:
                if part(x[0]) != part(y[0]):
                    out[(x, y)] = 4 if s0 in (part(x[0]), part(y[0])) else 4 * (2 * k - 1)
        return out

    def legal(self, E):
        bal = Counter()
        toB = Counter()
        toC = Counter()
        tot = Counter()
        for (x, y), val in E.items():
            bal[x] += eps(self.S, x[0], y[0]) * val
            bal[y] += eps(self.S, y[0], x[0]) * val
            px, py = part(x[0]), part(y[0])
            tot[frozenset((px, py))] += val
            for u, v in ((x, y), (y, x)):
                if part(u[0]) == 0:
                    (toB if part(v[0]) == 1 else toC)[u] += val
        ok = all(v == 0 for v in bal.values())
        ok = ok and all(toB[u] == toC[u] for u in self.labels if part(u[0]) == 0)
        ok = ok and tot[frozenset((1, 2))] == (2 * self.k - 1) * tot[frozenset((0, 1))]
        return ok, tot[frozenset((0, 1))]

    def lift(self, w, fixed, avoid=()):
        """A lift of w with prescribed clones at some positions; `avoid` = (type, clone) pairs to keep free."""
        m = self.m
        out = [None] * len(w)
        usedc = defaultdict(set)
        for p, c in fixed.items():
            assert c not in usedc[w[p]]
            usedc[w[p]].add(c)
            out[p] = (w[p], c)
        for t, c in avoid:
            usedc[t].add(c)
        for p, t in enumerate(w):
            if out[p] is None:
                c = next(c for c in range(m) if c not in usedc[t])
                usedc[t].add(c)
                out[p] = (t, c)
        assert len(set(out)) == len(w)
        return out

    def transfer(self, E):
        """Section 4: E as a signed sum of lifts of pure A walks. Returns (sum as a vector, total cost)."""
        k, m, S = self.k, self.m, self.S
        acc = Counter()
        cost = 0
        # collapse and solve on the 31 rows
        bar = [0] * 48
        for (x, y), val in E.items():
            bar[PIDX[key(x[0], y[0])]] += val
        assert all(sum(a * b for a, b in zip(e, bar)) == 0 for e in equations(k, S))
        low = list(bar)
        for bt in range(4, 8):
            tot = sum(bar[PIDX[key(a, bt)]] for a in range(4))
            sq = square_through(bt, 2)
            for i in range(4):
                low[PIDX[key(sq[i], sq[(i + 1) % 4])]] -= self.laps * tot
        assert all(sum(a * b for a, b in zip(e, low)) == 0 for e in equations(self.k0, S))
        coef = [sum(self.inv[j][i] * low[self.rows[i]] for i in range(31)) for j in range(31)]
        chk = [0] * 48
        for cf, w in zip(coef, self.basis):
            if cf:
                ext = extend_pure(w, 0, self.laps, "first", S)
                for i, x in enumerate(vec(ext)):
                    chk[i] += cf * x
                lvec(occ_lift(ext), cf, acc)
                cost += abs(cf)
        assert chk == bar
        assert cost <= 154 * k * sum(abs(x) for x in bar)
        R = Counter(E)
        for e, val in acc.items():
            R[e] -= val
        normR = sum(abs(v) for v in R.values())
        col = Counter()
        for (x, y), val in R.items():
            col[key(x[0], y[0])] += val
        assert all(v == 0 for v in col.values())
        # distinguish the clones one type at a time
        Rrow = defaultdict(Counter)
        for (x, y), val in R.items():
            if val:
                Rrow[x][y] += val
                Rrow[y][x] += val
        movecost = 0
        for u in range(12):
            nbt = [x for x in range(12) if part(x) != part(u)]
            verts = [(x, l) for x in nbt for l in (range(m) if x < u else (0,))]
            adjt = defaultdict(set)
            for (uu, a, c) in self.wit:
                if uu == u:
                    adjt[a].add(c)
            adj = {v: [w for w in verts if w[0] in adjt[v[0]]] for v in verts}
            parent, root, depth = {}, {}, {}
            for v0 in verts:
                if v0 in root:
                    continue
                root[v0] = v0
                depth[v0] = 0
                dq = deque([v0])
                while dq:
                    x = dq.popleft()
                    for y in adj[x]:
                        if y not in root:
                            root[y] = v0
                            parent[y] = x
                            depth[y] = depth[x] + 1
                            dq.append(y)
            assert max(depth.values()) <= 7
            for j in range(1, m):
                d = Counter()
                for y, val in Rrow[(u, j)].items():
                    d[y if y[0] < u else (y[0], 0)] += val
                ecoef = Counter()
                for v in verts:
                    if v == root[v] or d[v] == 0:
                        continue
                    sgn, cur = 1, v
                    while cur != root[cur]:
                        ecoef[lkey(cur, parent[cur])] += sgn * d[v]
                        movecost += 2 * abs(d[v])
                        sgn, cur = -sgn, parent[cur]
                back = Counter()
                for (v, w), cf in ecoef.items():
                    back[v] += cf
                    back[w] += cf
                assert all(back[v] == d[v] for v in verts), "row is not a combination of link edges"
                for (v, w), cf in ecoef.items():
                    if not cf:
                        continue
                    walk, p = self.wit[(u, v[0], w[0])]
                    n = len(walk)
                    W1 = self.lift(walk, {p: 0, (p - 1) % n: v[1], (p + 1) % n: w[1]}, avoid=[(u, j)])
                    W2 = list(W1)
                    W2[p] = (u, j)
                    assert len(set(W2)) == n
                    lvec(W2, cf, acc)
                    lvec(W1, -cf, acc)
        cost += movecost
        assert movecost <= 28 * normR
        return acc, cost

    def run(self, r, s, t):
        k, m, g, H, L, S = self.k, self.m, self.g, self.H, self.L, self.S
        assert r <= s <= t and (r - s) % 2 == 0 and (s - t) % 2 == 0
        assert (r * s + r * t + s * t) % L == 0 and t * (r + s) <= 2 * k * r * s
        N = (r * s + r * t + s * t) // L
        x, y, z = (s * t - N) // 2, (r * t - N) // 2, (r * s - N) // 2
        assert x >= y >= z >= 0 and x + y + z == (k - 1) * N and y - z == r * (t - s) // 2
        # weights
        n = {}
        for p, size in enumerate((r, s, t)):
            a, e = divmod(size, 4)
            for i, wt in enumerate((a + (e + 1) // 2, a + e // 2, a, a)):
                for c in range(m):
                    n[(4 * p + i, c)] = wt // m + (1 if c < wt % m else 0)
            assert sum(n[(4 * p + i, c)] for i in range(4) for c in range(m)) == size
        assert all(abs(Fraction(n[v]) - Fraction((r, s, t)[part(v[0])], g)) <= 2 for v in n)
        D = Counter()
        for i, a in enumerate(self.labels):
            for b in self.labels[i + 1:]:
                if part(a[0]) != part(b[0]):
                    D[(a, b)] = n[a] * n[b]
        assert self.legal_balance_only(D)
        P = (k - 1) * H
        delta = (t - s) // 2
        c, z0 = divmod(z, P)
        Alab = [v for v in self.labels if part(v[0]) == 0]
        d = (g * delta * min(n[v] for v in Alab)) // P
        b = c + d
        UA, UB, UC = self.packet(0), self.packet(1), self.packet(2)
        Dp = Counter(D)
        for e in UB:
            Dp[e] -= b * UB[e] + c * UC[e]
        T = 0
        for v in Alab:
            Dv = n[v] * delta - d * (P // g)
            assert P % g == 0 and Dv >= 0
            if Dv:
                lvec(self.lift(self.Y[v[0]], {3: v[1]}), -Dv, Dp)
            T += Dv
        if z0:
            lvec(self.lift(self.Y[0], {3: 0}), -z0, Dp)
            lvec(self.lift(self.Z[0], {3: 0}), -z0, Dp)
        T += 2 * z0
        assert T == 2 * z0 + r * delta - d * P
        Np = N - (b + c) * H - T
        ok, ab = self.legal(Dp)
        assert ok and ab == Np, "D' is not legal"
        J = Np // H
        E = Counter(Dp)
        for e in UA:
            E[e] -= J * UA[e]
        ok, ab = self.legal(E)
        assert ok and 0 <= ab < H
        got, cost = self.transfer(E)
        assert all(got[e] == E[e] for e in set(got) | set(E)), "transfer lemma: the sum is not E"
        normE = sum(abs(v) for v in E.values())
        assert cost <= 11000 * k * k * normE
        return normE, cost, J

    def legal_balance_only(self, D):
        bal = Counter()
        for (x, y), val in D.items():
            bal[x] += eps(self.S, x[0], y[0]) * val
            bal[y] += eps(self.S, y[0], x[0]) * val
        return all(v == 0 for v in bal.values())


def find_triples(k, lo, count):
    """A few triples with (1): one with two equal parts, one on the equality curve with distinct parts, others."""
    L = 2 * k + 1
    out, seen_kind = [], set()
    for r in range(lo, lo + 200):
        for s in range(r, 2 * k * r):
            if (r - s) % 2:
                continue
            for t in range(s, 2 * k * r):
                if (s - t) % 2 or (r * s + r * t + s * t) % L or t * (r + s) > 2 * k * r * s:
                    continue
                kind = ("eq" if t * (r + s) == 2 * k * r * s else "in", len({r, s, t}), r % 2)
                if kind in seen_kind:
                    continue
                seen_kind.add(kind)
                out.append((r, s, t))
                if len(out) >= count:
                    return out
    return out


def part6():
    lines = []
    for k in (4, 5, 6, 7):
        A = Assembly(k)
        for (r, s, t) in find_triples(k, 30 + 7 * k, 5):
            normE, cost, J = A.run(r, s, t)
            eq = "=" if t * (r + s) == 2 * k * r * s else "<"
            lines.append(f"   length {2 * k + 1}, K_({r},{s},{t}) [t(r+s) {eq} 2krs]: D' legal; E (norm {normE}) rebuilt exactly from "
                         f"{cost} signed words, bound {11000 * k * k * normE}")
    print("6. Sections 4, 6 and 7 in exact signed arithmetic (the size bound of the theorem is far out of reach, so")
    print("   the number J of packets is not large enough here; everything else is as in the proof):")
    print("\n".join(lines))


if __name__ == "__main__":
    part1()
    part2()
    part3()
    part4()
    part5()
    if "--assembly" in sys.argv:
        part6()
    print("ALL PASS")
