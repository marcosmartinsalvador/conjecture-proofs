#!/usr/bin/env python3
"""Test script for PROOF.md (outerthickness of K_{4m+3}).  Standard library only.

It follows the proof, not the search programs in work/:

  parts(m, sol)      builds the m+1 graphs of Theorem A from the formulas of PROOF.md, each with
                     the circular order given in the proof (Lemmas 1, 2, 3)
  check_decomposition  every graph has no two crossing chords in its circular order, the graphs
                     are edge-disjoint, and together they hold every edge of K_{4m+3}
  strict(m, sol)     the conditions (S0)-(S4) of PROOF.md section 2 (hypothesis of Theorem A)
  blow(pat, w)       the blow-up of Theorem B
  family_check(fam)  the hypotheses of Theorem C (section 3b): base strict, (G1)-(G4)
  grow(fam, k)       the strict solution of size q + k s built in the proof of Theorem C
  lift(sol, d)       the strict solution of size d u built in the proof of Theorem D (section 3c)

A family is a dict  {"q", "s", "A", "B", "C", "dia", "g"}  with items [kind, z, P, e, gamma]
and g the list of the 4q growth values.

A solution is a dict  {"q": m, "A": [...], "B": [...], "C": [...], "dia": [...]}  with items
[kind, z, p, e]:  "T" = tripod T(z; p, e) = {z, z+m+p, z+2m-p-e};  "P" = ear on the zigzag edge
{z+p, z+m-p-e};  "M" = ear on the corner-middle edge {z, z+m+floor(m/2)};  "dia" lists the m
left-over diameters.  Old vertices are 0..4m-1, the new ones are "A", "B", "C".

Usage:  python3 verify.py            all certificates in certs/ (see the table at the end)
        python3 verify.py FILE w...  blow-ups of one pattern file
"""
import sys, os, json, itertools

HERE = os.path.dirname(os.path.abspath(__file__))
LETTERS = "ABC"



def ekey(a, b):
    """unordered pair as a sortable tuple (old vertices are ints, letters are strings)"""
    ta = (0, a) if isinstance(a, int) else (1, a)
    tb = (0, b) if isinstance(b, int) else (1, b)
    return (a, b) if ta < tb else (b, a)


# ---------------------------------------------------------------- Lemma 1: the base graphs

def zigzag(m, c):
    """the path W_c = (c+m, c+2m-1, c+m+1, c+2m-2, ...) on the m vertices c+m .. c+2m-1"""
    n = 4 * m
    lo, hi = c + m, c + 2 * m - 1
    seq = [lo]; lo += 1
    while lo <= hi:
        seq.append(hi); hi -= 1
        if lo <= hi: seq.append(lo); lo += 1
    return [x % n for x in seq]


def base_graph(m, i, diagonal):
    """G_i: boundary cycle (list) and edge set.  diagonal = 0 uses {i, i+2m}, 1 uses {i+m, i+3m}."""
    n = 4 * m
    cycle = []; E = set()
    for k in range(4):
        c = (i + k * m) % n
        W = zigzag(m, c)
        assert W[-1] == (c + m + m // 2) % n
        cycle += [c] + W[::-1][:-1]            # c, middle vertex, ..., c+2m-1; then the corner c+m follows
        for x in W: E.add(ekey(c, x))           # square side {c, c+m} and the fan of c
        for x, y in zip(W, W[1:]): E.add(ekey(x, y))   # zigzag edges
    assert len(cycle) == n and len(set(cycle)) == n
    E.add(ekey((i + diagonal * m) % n, (i + diagonal * m + 2 * m) % n))
    assert len(E) == 2 * n - 3
    return cycle, E


# ---------------------------------------------------------------- Theorem A: the m+1 graphs

def item_vertices(m, item):
    kind, z, p, e = item
    n = 4 * m
    if kind == "T": return [z % n, (z + m + p) % n, (z + 2 * m - p - e) % n]
    if kind == "P": return [(z + p) % n, (z + m - p - e) % n]
    if kind == "M": return [z % n, (z + m + m // 2) % n]
    raise ValueError(kind)


def item_class(m, item):
    return item[1] % m


def item_edge(m, item):
    """the boundary edge the item stands on"""
    vs = item_vertices(m, item)
    return ekey(*vs[-2:])


def zones(m, sol):
    n = 4 * m
    cov = {v: [] for v in range(n)}
    for X in LETTERS:
        for it in sol[X]:
            for v in item_vertices(m, it): cov[v].append(X)
    zone = {}
    for v in range(n):
        assert len(cov[v]) == 2 and cov[v][0] != cov[v][1], ("(S2) fails at vertex", v, cov[v])
        zone[v] = [X for X in LETTERS if X not in cov[v]][0]
    return zone


def leftover_graph(m, sol):
    """R: the feet edges of the tripods and the left-over diameters"""
    n = 4 * m
    R = []
    for X in LETTERS:
        for it in sol[X]:
            if it[0] == "T": R.append(item_edge(m, it))
    for u, v in sol["dia"]: R.append(ekey(u % n, v % n))
    return R


def paths_of(vertices, R):
    """the components of the linear forest (vertices, R), each as a path (list); isolated vertices too"""
    adj = {v: [] for v in vertices}
    for a, b in R:
        adj[a].append(b); adj[b].append(a)
    assert all(len(x) <= 2 for x in adj.values()), "(S4) fails: a vertex of degree 3"
    seen = set(); out = []
    for s in sorted(vertices):
        if s in seen or len(adj[s]) == 2: continue
        path = [s]; seen.add(s)
        while True:
            nxt = [y for y in adj[path[-1]] if y not in seen]
            if not nxt: break
            path.append(nxt[0]); seen.add(nxt[0])
        out.append(path)
    assert len(seen) == len(vertices), "(S4) fails: a cycle"
    return out


def strict(m, sol):
    """conditions (S0)-(S4) of PROOF.md"""
    n = 4 * m
    # (S0) one item per letter and class, of an allowed shape; one left-over diameter per class
    for X in LETTERS:
        assert sorted(item_class(m, it) for it in sol[X]) == list(range(m)), "(S0) classes"
        for kind, z, p, e in sol[X]:
            if kind == "M": continue
            assert kind in "TP" and e in (0, 1) and 1 <= 2 * p + e <= m - 1, "(S0) shape"
    dia = [ekey(u % n, v % n) for u, v in sol["dia"]]
    assert all((v - u) % n == 2 * m for u, v in dia) and sorted(u % m for u, v in dia) == list(range(m)), "(S0) diameters"
    # (S1) in one part the letters stand on different boundary edges
    for i in range(m):
        es = [item_edge(m, it) for X in LETTERS for it in sol[X] if item_class(m, it) == i]
        assert len(es) == 3 and len(set(es)) == 3, ("(S1) fails in part", i)
    # (S2) every old vertex gets exactly two letters
    zone = zones(m, sol)
    # (S3) every edge of R lies in one zone
    R = leftover_graph(m, sol)
    assert len(set(R)) == len(R), "(S4) a double edge"
    for a, b in R: assert zone[a] == zone[b], ("(S3) fails", a, b)
    # (S4) R is a linear forest
    paths_of(range(n), R)
    return True


def parts(m, sol):
    """the m+1 graphs of Theorem A, each as (circular order, edge set)"""
    n = 4 * m
    left = set(ekey(u % n, v % n) for u, v in sol["dia"])
    out = []
    for i in range(m):
        d0 = ekey(i, i + 2 * m)
        cycle, E = base_graph(m, i, 1 if d0 in left else 0)
        order = list(cycle)
        its = [(X, it) for X in LETTERS for it in sol[X] if item_class(m, it) == i]
        for X, it in its:                                   # tripods first, then ears (Lemma 2)
            if it[0] != "T": continue
            z, l, r = item_vertices(m, it)
            assert ekey(l, r) in E and ekey(z, l) in E and ekey(z, r) in E
            E.remove(ekey(l, r))
            for v in (z, l, r): E.add(ekey(v, X))
            order = insert_between(order, l, r, X)
        for X, it in its:
            if it[0] == "T": continue
            u, v = item_vertices(m, it)
            assert ekey(u, v) in E
            for x in (u, v): E.add(ekey(x, X))
            order = insert_between(order, u, v, X)
        out.append((order, E))
    # the last graph S_0 (Lemma 3)
    zone = zones(m, sol)
    R = leftover_graph(m, sol)
    E = set(R) | {ekey("A", "B"), ekey("B", "C"), ekey("A", "C")}
    order = []
    for X in LETTERS:
        order.append(X)
        NX = [v for v in range(n) if zone[v] == X]
        RX = [e for e in R if zone[e[0]] == X]
        for path in paths_of(NX, RX): order += path
        for v in NX: E.add(ekey(v, X))
    out.append((order, E))
    return out


def insert_between(order, u, v, X):
    """put X between the cyclically consecutive entries u, v of the list"""
    k = len(order)
    for j in range(k):
        a, b = order[j], order[(j + 1) % k]
        if {a, b} == {u, v}: return order[:j + 1] + [X] + order[j + 1:]
    raise AssertionError(("not consecutive on the boundary", u, v))


def noncrossing(order, E):
    """no two chords cross when the vertices sit on a circle in the given order"""
    pos = {v: j for j, v in enumerate(order)}
    assert len(pos) == len(order)
    ch = sorted((min(pos[a], pos[b]), -max(pos[a], pos[b])) for a, b in E)
    stack = []
    for a, nb in ch:
        b = -nb
        while stack and stack[-1] <= a: stack.pop()
        if stack and stack[-1] < b: return False
        stack.append(b)
    return True


def noncrossing_slow(order, E):
    pos = {v: j for j, v in enumerate(order)}
    ch = [tuple(sorted((pos[a], pos[b]))) for a, b in E]
    return not any(a < c < b < d or c < a < d < b for (a, b), (c, d) in itertools.combinations(ch, 2))


def check_decomposition(m, sol, slow=False):
    n = 4 * m; V = list(range(n)) + list(LETTERS)
    ps = parts(m, sol)
    assert len(ps) == m + 1
    seen = set()
    for order, E in ps:
        assert sorted(order, key=str) == sorted(V, key=str), "the order is not a list of all vertices"
        assert noncrossing(order, E), "two chords cross"
        if slow: assert noncrossing_slow(order, E)
        assert not (seen & E), "an edge lies in two graphs"
        seen |= E
    allE = set(ekey(a, b) for a, b in itertools.combinations(V, 2))
    assert seen == allE, "an edge of K_{4m+3} is missing"
    return True


# ---------------------------------------------------------------- Theorem B: the blow-up

def blow(pat, w):
    q = pat["q"]; m = q * w
    out = dict(q=m, A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, z, P, E in pat[X]:
            assert E == 0, "the pattern is not all-even"
            for o in range(w): out[X].append([kind, z * w + o, P * w, 0])
    for u, v in pat["dia"]:
        for o in range(w): out["dia"].append([u * w + o, (u * w + o + 2 * m) % (4 * m)])
    return out


# ---------------------------------------------------------------- Theorem D: lifting

def lift(sol, d):
    """Theorem D: from a strict solution of size u the d-fold lift of size d u.  Every item is
    repeated at the d anchors z + 4 u t (t = 0..d-1) with the same P and e; every diameter of D
    {a, a + 2u} becomes {a + 4 u t, a + 4 u t + 2 d u}."""
    u = sol["q"]; m = d * u; n = 4 * m
    out = dict(q=m, A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, z, P, E in (it[:4] for it in sol[X]):
            for t in range(d): out[X].append([kind, (z % (4 * u) + 4 * u * t) % n, P, E])
    for a, b in sol["dia"]:
        a0 = min(a % (4 * u), b % (4 * u))
        for t in range(d): out["dia"].append([(a0 + 4 * u * t) % n, (a0 + 4 * u * t + 2 * m) % n])
    return out


def has_middle_ear(sol):
    return any(it[0] == "M" for X in LETTERS for it in sol[X])


def all_even(pat):
    return all(E == 0 for X in LETTERS for kind, z, P, E in pat[X]) and (pat["q"] % 2 == 0 or all(k != "M" for X in LETTERS for k, z, P, E in pat[X]))


def family_check(fam):
    """hypotheses of Theorem C (PROOF.md, section 3b): the base is a strict solution without
    middle ears, and (G1)-(G4) hold"""
    q, s, g = fam["q"], fam["s"], fam["g"]; n = 4 * q
    assert len(g) == n and all(isinstance(x, int) and x >= 0 for x in g) and sum(g) == 4 * s
    base = dict(q=q, dia=fam["dia"])
    for X in LETTERS: base[X] = [it[:4] for it in fam[X]]
    assert strict(q, base)
    pre = [0]
    for x in g: pre.append(pre[-1] + x)
    def Lam(v):                                   # Lambda, extended to all integers
        k, r = divmod(v, n)
        return pre[r] + 4 * s * k
    def gg(v): return g[v % n]
    row = {}                                      # (letter or "D", class) -> (mu, g)
    for X in LETTERS:
        for kind, z, P, e, gam in fam[X]:
            assert kind in ("T", "P"), "a family has no middle ear"
            assert isinstance(gam, int) and gam >= 0 and 2 * gam <= s, "gamma"
            if kind == "T":
                l, r = z + q + P, z + 2 * q - P - e
                assert Lam(l) - Lam(z) == s + gam and Lam(r) - Lam(z) == 2 * s - gam, "(G1)"
                assert gg(l) == gg(z) == gg(r), "(G1)"
                lam, gi = Lam(z), gg(z)
            else:
                u, v = z + P, z + q - P - e
                assert Lam(v) - Lam(u) == s - 2 * gam and gg(u) == gg(v), "(G2)"
                lam, gi = Lam(u) - gam, gg(u)
            c, k = z % q, z // q                  # anchor z = c + k q
            row[(X, c)] = (lam - k * s, gi)
    for u, v in fam["dia"]:
        assert (v - u) % n == 2 * q
        assert Lam(u + 2 * q) - Lam(u) == 2 * s and gg(u) == gg(u + 2 * q), "(G3)"
        row[("D", u % q)] = (Lam(u) - (u // q) * s, gg(u))
    for X in list(LETTERS) + ["D"]:
        for c in range(q - 1):
            assert row[(X, c + 1)][0] == row[(X, c)][0] + row[(X, c)][1], "(G4)"
        assert row[(X, 0)][0] == row[(X, q - 1)][0] + row[(X, q - 1)][1] - s, "(G4)"
    return True


def grow(fam, b):
    """the solution of size q + b s constructed in the proof of Theorem C"""
    q, s, g = fam["q"], fam["s"], fam["g"]; n = 4 * q; m = q + b * s; N = 4 * m
    pre = [0]
    for x in g: pre.append(pre[-1] + x)
    def pi(v):
        k, r = divmod(v, n)
        return r + b * pre[r] + N * k
    out = dict(q=m, A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, z, P, e, gam in fam[X]:
            p = P + b * gam
            if kind == "T":
                for i in range(b * g[z % n] + 1): out[X].append(["T", (pi(z) + i) % N, p, e])
            else:
                u = z + P
                for i in range(b * g[u % n] + 1): out[X].append(["P", (pi(u) + i - p) % N, p, e])
    for u, v in fam["dia"]:
        for i in range(b * g[u % n] + 1): out["dia"].append([(pi(u) + i) % N, (pi(u) + i + 2 * m) % N])
    return out


# ---------------------------------------------------------------- Section 3d: twisted solutions

def tw_vertices(u, eps, item):
    kind, a, p, e = item[:4]
    n = 4 * u
    if kind == "T": return [a % n, (a + eps * u + p) % n, (a + 2 * u - p - e) % n]
    if kind == "P": return [(a + p) % n, (a + eps * u - p - e) % n]
    raise ValueError(kind)


def twisted(tw):
    """the Definition of section 3d: a twisted solution of size u, type eps and reach beta"""
    u, eps, beta = tw["u"], tw["eps"], tw["beta"]; n = 4 * u
    assert u >= 1 and eps in (1, 3) and beta >= 1
    cov = {v: [] for v in range(n)}; owner = {}; R = []
    for X in LETTERS:
        assert sorted(it[1] % u for it in tw[X]) == list(range(u)), "one item of every class"
        for it in tw[X]:
            kind, a, p, e = it[:4]
            assert kind in ("T", "P") and e in (0, 1) and isinstance(p, int) and p >= 0, "shape"
            assert 1 <= 2 * p + e <= beta * u - 1, "shape (reach)"
            vs = tw_vertices(u, eps, it)
            for v in vs: cov[v].append(X)
            ed = ekey(*vs[-2:])
            assert owner.setdefault(ed, X) == X, "(T1) fails"
            if kind == "T": R.append(ed)
    zone = {}
    for v in range(n):
        assert len(cov[v]) == 2 and cov[v][0] != cov[v][1], ("(T2) fails at vertex", v)
        zone[v] = [X for X in LETTERS if X not in cov[v]][0]
    dia = [ekey(a % n, b % n) for a, b in tw["dia"]]
    assert all((b - a) % n == 2 * u for a, b in dia) and sorted(a % u for a, b in dia) == list(range(u)), "diameters"
    R += dia
    assert len(R) == 3 * u and len(set(R)) == len(R), "(T4) fails: a repeated pair"
    for a, b in R: assert zone[a] == zone[b], ("(T3) fails", a, b)
    paths_of(range(n), R)                         # (T4): maximum degree 2 and no cycle
    return True


def tw_all_even(tw):
    return all(it[3] == 0 for X in LETTERS for it in tw[X])


def tw_lift(tw, d):
    """Theorem E: the strict solution of size d u (d >= beta, d = eps mod 4)"""
    u, eps, beta = tw["u"], tw["eps"], tw["beta"]; m = d * u; n = 4 * m
    assert d >= beta and d % 4 == eps
    out = dict(q=m, A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, a, p, e in (it[:4] for it in tw[X]):
            for t in range(d): out[X].append([kind, (a % (4 * u) + 4 * u * t) % n, p, e])
    for a, b in tw["dia"]:
        a0 = min(a % (4 * u), b % (4 * u))
        for t in range(d): out["dia"].append([(a0 + 4 * u * t) % n, (a0 + 4 * u * t + 2 * m) % n])
    return out


def tw_stretch(tw, w):
    """Theorem F: the all-even twisted solution of size u w"""
    u = tw["u"]; n = 4 * u * w
    assert tw_all_even(tw)
    out = dict(u=u * w, eps=tw["eps"], beta=tw["beta"], A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, a, p, e in (it[:4] for it in tw[X]):
            for i in range(w): out[X].append([kind, (w * (a % (4 * u)) + i) % n, w * p, 0])
    for a, b in tw["dia"]:
        a0 = min(a % (4 * u), b % (4 * u))
        for i in range(w): out["dia"].append([(w * a0 + i) % n, (w * a0 + i + 2 * u * w) % n])
    return out


def tw_family_check(fam):
    """hypotheses of Theorem G: the base is a twisted solution, and (G1'), (G2'), (G3), (G4)"""
    q, s, eps, beta, g = fam["q"], fam["s"], fam["eps"], fam["beta"], fam["g"]; n = 4 * q
    assert len(g) == n and all(isinstance(x, int) and x >= 0 for x in g) and sum(g) == 4 * s
    base = dict(u=q, eps=eps, beta=beta, dia=fam["dia"])
    for X in LETTERS: base[X] = [it[:4] for it in fam[X]]
    assert twisted(base)
    pre = [0]
    for x in g: pre.append(pre[-1] + x)
    def Lam(v):
        k, r = divmod(v, n)
        return pre[r] + 4 * s * k
    def gg(v): return g[v % n]
    row = {}
    for X in LETTERS:
        for kind, a, P, e, gam in fam[X]:
            assert 0 <= a < n and isinstance(gam, int) and 0 <= 2 * gam <= beta * s, "gamma"
            if kind == "T":
                l, r = a + eps * q + P, a + 2 * q - P - e
                assert Lam(l) - Lam(a) == eps * s + gam and Lam(r) - Lam(a) == 2 * s - gam, "(G1')"
                assert gg(l) == gg(a) == gg(r), "(G1')"
                lam, gi = Lam(a), gg(a)
            else:
                x, y = a + P, a + eps * q - P - e
                assert Lam(y) - Lam(x) == eps * s - 2 * gam and gg(x) == gg(y), "(G2')"
                lam, gi = Lam(x) - gam, gg(x)
            c, h = a % q, a // q
            row[(X, c)] = (lam - h * s, gi)
    for a, b in fam["dia"]:
        assert 0 <= a < n and b == a + 2 * q
        assert Lam(a + 2 * q) - Lam(a) == 2 * s and gg(a) == gg(a + 2 * q), "(G3)"
        row[("D", a % q)] = (Lam(a) - (a // q) * s, gg(a))
    for X in list(LETTERS) + ["D"]:
        for c in range(q - 1):
            assert row[(X, c + 1)][0] == row[(X, c)][0] + row[(X, c)][1], "(G4)"
        assert row[(X, 0)][0] == row[(X, q - 1)][0] + row[(X, q - 1)][1] - s, "(G4)"
    return True


def tw_grow(fam, k):
    """the twisted solution of size q + k s constructed in the proof of Theorem G"""
    q, s, g = fam["q"], fam["s"], fam["g"]; n = 4 * q; m = q + k * s; N = 4 * m
    pre = [0]
    for x in g: pre.append(pre[-1] + x)
    def pi(v):
        j, r = divmod(v, n)
        return r + k * pre[r] + N * j
    out = dict(u=m, eps=fam["eps"], beta=fam["beta"], A=[], B=[], C=[], dia=[])
    for X in LETTERS:
        for kind, a, P, e, gam in fam[X]:
            p = P + k * gam
            if kind == "T":
                for i in range(k * g[a % n] + 1): out[X].append(["T", (pi(a) + i) % N, p, e])
            else:
                x = a + P
                for i in range(k * g[x % n] + 1): out[X].append(["P", (pi(x) + i - p) % N, p, e])
    for a, b in fam["dia"]:
        for i in range(k * g[a % n] + 1): out["dia"].append([(pi(a) + i) % N, (pi(a) + i + 2 * m) % N])
    return out


def tw_lift_family(fam, d):
    """Remark after the Corollary of section 3d: the lift by d of data for Theorem G; data for Theorem C
    with base size d q and step d s"""
    q, s_, eps, beta = fam["q"], fam["s"], fam["eps"], fam["beta"]; n = 4 * d * q
    assert d >= beta and d % 4 == eps
    out = dict(q=d * q, s=d * s_, A=[], B=[], C=[], dia=[], g=list(fam["g"]) * d)
    for X in LETTERS:
        for kind, a_, P, e, gam in fam[X]:
            for t in range(d): out[X].append([kind, (a_ % (4 * q) + 4 * q * t) % n, P, e, gam])
    for a_, b_ in fam["dia"]:
        a0 = min(a_ % (4 * q), b_ % (4 * q))
        for t in range(d): out["dia"].append([(a0 + 4 * q * t) % n, (a0 + 4 * q * t + 2 * d * q) % n])
    return out


def check_explicit(cert):
    """a decomposition written out in full: every part has its circular order and its edge list"""
    n, t = cert["n"], cert["t"]
    assert len(cert["parts"]) == t
    seen = set()
    for part in cert["parts"]:
        E = set(ekey(a, b) for a, b in part["edges"])
        assert sorted(part["order"]) == list(range(n)) and noncrossing(part["order"], E) and noncrossing_slow(part["order"], E)
        seen |= E
    assert seen == set(itertools.combinations(range(n), 2)), "an edge of K_n is missing"
    return True


if __name__ == "__main__":
    if len(sys.argv) > 2:
        pat = json.load(open(sys.argv[1]))
        assert all_even(pat) and strict(pat["q"], pat)
        for w in map(int, sys.argv[2:]):
            mem = blow(pat, w); m = mem["q"]
            assert strict(m, mem) and check_decomposition(m, mem)
            print(f"q = {pat['q']}, w = {w}: K_{4 * m + 3} is the union of {m + 1} outerplanar graphs: checked", flush=True)
        sys.exit(0)
    cdir = os.path.join(HERE, "certs")
    # the Guy-Nowakowski graphs alone (Lemma 1)
    for m in range(1, 31):
        allE = set(ekey(a, b) for a, b in itertools.combinations(range(4 * m), 2))
        for choice in ("0", "1", "alt"):                   # which diagonal each G_i uses
            seen = set(); chosen = set()
            for i in range(m):
                dg = i % 2 if choice == "alt" else int(choice)
                cyc, E = base_graph(m, i, dg)
                assert noncrossing(cyc, E) and noncrossing_slow(cyc, E) and not (seen & E)
                seen |= E; chosen.add(ekey((i + dg * m) % (4 * m), (i + dg * m + 2 * m) % (4 * m)))
            dias = set(ekey(x, x + 2 * m) for x in range(2 * m))
            assert allE - seen == dias - chosen and len(dias - chosen) == m
    print("Lemma 1 checked for m = 1..30 (both diagonals)")
    # decompositions written out in full (the sizes without a strict solution)
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("explicit_n"): continue
        cert = json.load(open(os.path.join(cdir, f)))
        assert check_explicit(cert)
        print(f"{f}: K_{cert['n']} is the union of {cert['t']} outerplanar graphs: checked")
    # single strict solutions (finite cases)
    done = []
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("strict_m"): continue
        sol = json.load(open(os.path.join(cdir, f))); m = sol["q"]
        assert strict(m, sol) and check_decomposition(m, sol, slow=(m <= 12))
        done.append(m)
    done = sorted(set(done))
    print("strict solutions checked (Theorem A, full decomposition) for m =", done, " i.e. t =", [m + 1 for m in done])
    # lifts (Theorem D): d = 1 (mod 4) without middle ears, d = 1 (mod 8) with middle ears
    lifted = []
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("strict_m"): continue
        sol = json.load(open(os.path.join(cdir, f))); u = sol["q"]
        for d in (5, 9, 13, 17):
            if 4 * d * u + 3 > 450: continue
            if has_middle_ear(sol) and d % 8 != 1: continue
            mem = lift(sol, d); m = mem["q"]
            assert m == d * u and has_middle_ear(mem) == has_middle_ear(sol)
            assert strict(m, mem) and check_decomposition(m, mem)
            lifted.append((u, d))
    print("lifts checked in full (Theorem D), as (u, d) with size d u:", lifted, flush=True)
    # the nine sizes of part (3) of the Theorem: strict solutions without middle ears
    part3 = {8: "strict_m08_nomid.json", 10: "strict_m10_nomid.json", 11: "strict_m11.json",
             13: "strict_m13_nomid.json", 14: "strict_m14_nomid.json", 16: "strict_m16.json",
             17: "strict_m17.json", 19: "strict_m19.json", 20: "strict_m20.json"}
    for u, f in part3.items():
        sol = json.load(open(os.path.join(cdir, f)))
        assert sol["q"] == u and not has_middle_ear(sol) and strict(u, sol)
        assert (u, 5) in lifted
    print("part (3): strict solutions without middle ears for u =", sorted(part3), "; their lifts with d = 5 are among the lifts checked")
    # the lift with d = 5 of a solution with a middle ear is not a strict solution (remark after Theorem D)
    sol = json.load(open(os.path.join(cdir, "strict_m08.json")))
    assert has_middle_ear(sol)
    try:
        bad = strict(40, lift(sol, 5))
    except AssertionError:
        bad = False
    assert not bad
    # all-even patterns and their blow-ups
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("pattern_q"): continue
        pat = json.load(open(os.path.join(cdir, f))); q = pat["q"]
        assert all_even(pat) and strict(q, pat)
        ws = []
        for w in range(1, 400 // (4 * q) + 2):
            mem = blow(pat, w); m = mem["q"]
            assert strict(m, mem) and check_decomposition(m, mem, slow=(m <= 12))
            ws.append(w)
        print(f"pattern of size {q} ({f}): all-even, strict; blow-ups w = {ws[0]}..{ws[-1]} checked in full (up to K_{4 * q * ws[-1] + 3})", flush=True)

    # growing families (Theorem C)
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("family_q"): continue
        fam = json.load(open(os.path.join(cdir, f))); q, s_ = fam["q"], fam["s"]
        assert family_check(fam)
        ms = []
        b = 0
        while 4 * (q + b * s_) + 3 <= 450 or b <= 3:
            mem = grow(fam, b); m = mem["q"]
            assert m == q + b * s_ and strict(m, mem) and check_decomposition(m, mem, slow=(m <= 12))
            ms.append(m); b += 1
        print(f"family of sizes {q} + {s_} k ({f}): hypotheses of Theorem C hold; members k = 0..{b - 1} (m = {ms[0]}, ..., {ms[-1]}) checked in full (up to K_{4 * ms[-1] + 3})", flush=True)

    # twisted solutions (section 3d): Theorem E (lifting) and Theorem F (stretching)
    FULL = 500                                    # full check of the m + 1 graphs up to this many vertices
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("twisted_u"): continue
        tw = json.load(open(os.path.join(cdir, f))); u, eps, beta = tw["u"], tw["eps"], tw["beta"]
        assert twisted(tw)
        ds = [d for d in range(eps, beta + 40, 4) if d >= beta]
        lifted = []
        for d in ds[:4]:
            mem = tw_lift(tw, d); m = mem["q"]
            assert m == d * u and strict(m, mem) and not has_middle_ear(mem)
            if 4 * m + 3 <= FULL: assert check_decomposition(m, mem)
            lifted.append(d)
        note = ""
        if tw_all_even(tw):
            for w in (2, 3):
                st = tw_stretch(tw, w)
                assert st["u"] == u * w and twisted(st) and tw_all_even(st)
                for d in ds[:2]:
                    mem = tw_lift(st, d); m = mem["q"]
                    assert m == d * u * w and strict(m, mem)
                    if 4 * m + 3 <= FULL: assert check_decomposition(m, mem)
            note = f"; all-even, stretched by w = 2, 3 (Theorem F) and lifted by d = {ds[0]}, {ds[1]}"
        print(f"twisted solution of size {u}, type {eps}, reach {beta} ({f}): (T1)-(T4) hold; lifts d = {lifted} are strict solutions (Theorem E){note}", flush=True)
    # growing twisted families (Theorem G)
    for f in sorted(os.listdir(cdir)):
        if not f.startswith("twfamily_q"): continue
        fam = json.load(open(os.path.join(cdir, f))); q, s_, eps, beta = fam["q"], fam["s"], fam["eps"], fam["beta"]
        assert tw_family_check(fam)
        ds = [d for d in range(eps, beta + 40, 4) if d >= beta]
        us = []
        for k in range(6):
            tw = tw_grow(fam, k); u = tw["u"]
            assert u == q + k * s_ and twisted(tw)
            for d in ds[:2]:
                mem = tw_lift(tw, d); m = mem["q"]
                assert m == d * u and strict(m, mem)
                if 4 * m + 3 <= FULL: assert check_decomposition(m, mem)
            us.append(u)
        L = tw_lift_family(fam, ds[0])                # the Remark of section 3d
        assert family_check(L)
        for k in (0, 1, 2):
            mem = grow(L, k); m = mem["q"]
            assert m == ds[0] * (q + k * s_) and strict(m, mem) and not has_middle_ear(mem)
        print(f"twisted family of sizes {q} + {s_} k, type {eps}, reach {beta} ({f}): hypotheses of Theorem G hold; members of sizes {us} are twisted solutions; their lifts by d = {ds[0]}, {ds[1]} are strict solutions; the family lifted by d = {ds[0]} satisfies the hypotheses of Theorem C", flush=True)

    # part (4) of the Theorem and the Corollary, following their proofs (section 4)
    load = lambda f: json.load(open(os.path.join(cdir, f)))

    def tw_of(u, eps):
        """the twisted solution of size u and type eps named in the proof of part (4)"""
        assert u >= 4 and u != 6 and eps in (1, 3)
        if u % 4 == 0: return tw_stretch(load(f"twisted_u04_e{eps}.json"), u // 4)
        if u == 5: return load(f"twisted_u05_e{eps}.json")
        if u == 7 and eps == 3: return load("twisted_u07_e3.json")
        q = {1: 9, 2: 10, 3: 7 if eps == 1 else 11}[u % 4]
        assert u >= q and (u - q) % 4 == 0
        return tw_grow(load(f"twfamily_q{q:02d}_s4_e{eps}.json"), (u - q) // 4)

    UMAX = 150
    for u in range(4, UMAX + 1):
        if u == 6: continue
        for eps in (1, 3):
            tw = tw_of(u, eps)
            assert tw["u"] == u and tw["eps"] == eps and tw["beta"] <= (5 if eps == 1 else 7) and twisted(tw)
            d = 5 if eps == 1 else 7
            mem = tw_lift(tw, d); m = mem["q"]
            assert m == d * u and strict(m, mem)
            if 4 * m + 3 <= FULL: assert check_decomposition(m, mem)
    print(f"part (4): for every u from 4 to {UMAX} except 6 and both types, the twisted solution named in the proof has reach <= 5 (type 1), <= 7 (type 3); its lift by d = 5, resp. 7, is a strict solution", flush=True)

    def is_prime(x): return x > 1 and all(x % p for p in range(2, int(x ** .5) + 1))
    MMAX = 1200; cor = []; full = 0
    for m in range(22, MMAX + 1):
        if is_prime(m) or (m % 2 == 0 and is_prime(m // 2)) or m & (m - 1) == 0: continue    # the open cases
        if m % 3 == 0: continue                                                              # part (2)
        a = 0; v = m
        while v % 2 == 0: v //= 2; a += 1
        if a >= 2: u, d = 2 ** a, v
        else:
            x = min(p for p in range(5, v + 1, 2) if v % p == 0)
            assert x < v
            u, d = 2 ** a * (v // x), x
        assert u * d == m and d % 2 == 1 and d >= 5 and u >= 4 and u != 6
        mem = tw_lift(tw_of(u, d % 4), d)
        assert mem["q"] == m and strict(m, mem)
        if 4 * m + 3 <= FULL: assert check_decomposition(m, mem); full += 1
        cor.append(m)
    print(f"Corollary: for the {len(cor)} values of t - 1 from 22 to {MMAX} that are not a prime, twice a prime, a power of 2 or a multiple of 3, the strict solution of the proof was built and checked ((S0)-(S4); the first {full} also with the full check of the t graphs)", flush=True)
