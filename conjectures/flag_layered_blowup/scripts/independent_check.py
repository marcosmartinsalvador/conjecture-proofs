# A second, independent check of the constructions in ../PROOF.md, written for the review
# of that proof. It is written from the formulas in PROOF.md and the definitions of
# arXiv:2611.08071v1 (Sections 2 and 7), and it does not import the other scripts here.
#
#   1-layered family of r-sets: a set of r-subsets of a finite set, partitioned into nonempty
#     layers L_0..L_N, such that for every nonempty S the set of t with S <= F for some F in L_t
#     is an interval.
#   flag: no facet lies in an (r+1)-clique of the graph whose edges are the pairs of vertices
#     contained in a common facet.
#
# A family is a dict {frozenset: layer}.  usage: python3 independent_check.py [quick|full]
import sys, itertools, random, math

def check(layer_of, r, brute_flag=False):
    """-> (m, members, layers, consecutive, one_layered, flag), all from the definitions."""
    ground = set()
    for F in layer_of:
        assert len(F) == r
        ground |= F
    layers = sorted(set(layer_of.values()))
    consecutive = (layers == list(range(len(layers))))
    seen = {}
    for F, t in layer_of.items():
        Fs = sorted(F, key=repr)
        for k in range(1, r + 1):
            for S in itertools.combinations(Fs, k):
                seen.setdefault(S, set()).add(t)
    one_layered = all(max(ts) - min(ts) + 1 == len(ts) for ts in seen.values())
    nb = {v: set() for v in ground}
    for F in layer_of:
        for a in F:
            nb[a] |= F
    for v in ground:
        nb[v].discard(v)
    if brute_flag:      # the definition, word for word
        flag = not any(w not in F and all(w in nb[x] for x in F) for F in layer_of for w in ground)
    else:               # the same thing through common neighbours
        flag = True
        for F in layer_of:
            common = None
            for x in F:
                common = set(nb[x]) if common is None else common & nb[x]
            if common - F:
                flag = False
                break
    return len(ground), len(layer_of), len(layers), consecutive, one_layered, flag

# ---- Proposition 2: the graph with about 2n layers ------------------------------------
def base_graph(B, T):
    w = 2 * B - 1
    lay = {}
    def put(a, b, c):
        if 0 <= c <= T - 1:
            F = frozenset([a, b])
            assert F not in lay, "two edges on one pair"
            lay[F] = c
    for i in range(-3 * w, T + 3 * w):
        for j in range(i + 1, i + w + 1):
            put(('r', i), ('r', j), i + j)
    for k in range(-4, T // (2 * B) + 5):
        for i in range(k * B, k * B + B):
            put(('h', k), ('r', i), 2 * i)
        for i in range(k * B, k * B + B - 1):
            put(('h', k), ('r', i + B), 2 * i + 1)
    return lay

# ---- Theorem 1: the blow-up -------------------------------------------------------------
def blowup(lay, q, s):
    out = {}
    for E, lam in lay.items():
        Es = sorted(E, key=repr)
        assert len(Es) == q
        for idx in itertools.product(range(s), repeat=q):
            F = frozenset([('copy', v, i) for v, i in zip(Es, idx)] + [('label', E)])
            assert F not in out
            out[F] = s * lam + sum(idx)
    return out

def cone(lay):          # Corollary 5
    return {F | {('apex',)}: t for F, t in lay.items()}

def counts(lay):
    V = set()
    for F in lay: V |= F
    return len(V), len(lay), len(set(lay.values()))

# ---- the block argument of Theorem 4 (the known upper bound), run on a given family ------
def blocks_ok(lay):
    """for a flag 1-layered family of triples: cut the layers into blocks as in the proof,
    check that the link of the chosen vertex in each block is a triangle-free graph and that
    each block has at most n_i - 2 layers; return (number of blocks, all inequalities hold)."""
    N1 = len(set(lay.values()))
    verts_of_layer = [set() for _ in range(N1)]
    for F, t in lay.items(): verts_of_layer[t] |= F
    s_i, k, ok = 0, 0, True
    while s_i <= N1 - 1:
        l_i = max(t for t in range(s_i, N1) if verts_of_layer[t] & verts_of_layer[s_i])
        v = sorted(verts_of_layer[l_i] & verts_of_layer[s_i], key=repr)[0]
        block = [F for F, t in lay.items() if s_i <= t <= l_i]
        n_i = len(set().union(*block))
        link = {F - {v}: t for F, t in lay.items() if s_i <= t <= l_i and v in F}
        if len(set(link.values())) != l_i - s_i + 1: ok = False      # v is in every layer of the block
        adj = {}
        for e in link:
            a, b = tuple(e)
            adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
        if any(adj[a] & adj[b] for e in link for a, b in [tuple(e)]): ok = False   # a triangle in the link
        if l_i - s_i + 1 > n_i - 2: ok = False
        s_i, k = l_i + 1, k + 1
    return k, ok

def random_one_layered(rng, n, r, members, t, tries=20000):
    allsets = [frozenset(c) for c in itertools.combinations(range(n), r)]
    for _ in range(tries):
        fam = rng.sample(allsets, members)
        lab = [rng.randrange(t) for _ in fam]
        lay = dict(zip(fam, lab))
        m, f, L, cons, ol, fl = check(lay, r)
        if cons and ol and L == t:
            return lay
    return None

def main(mode):
    bad = 0
    def expect(cond, msg):
        nonlocal bad
        if not cond:
            bad += 1
            print("  FAIL:", msg)

    # controls: the checker must reject these
    K4 = {frozenset([0,1]): 0, frozenset([0,2]): 1, frozenset([1,3]): 1, frozenset([0,3]): 2,
          frozenset([1,2]): 2, frozenset([2,3]): 3}
    c = check(K4, 2, brute_flag=True)
    print("control K4 labelling (1-layered, 4 layers, not flag):", c)
    expect(c[3] and c[4] and not c[5] and c[2] == 4, "K4 control")
    gap = {frozenset([0,1]): 0, frozenset([1,2]): 2, frozenset([2,3]): 1}
    c = check(gap, 2, brute_flag=True)
    print("control path with a gap (not 1-layered):", c)
    expect(not c[4], "gap control")
    notflag3 = {frozenset([0,1,2]): 0, frozenset([0,1,3]): 0, frozenset([0,2,3]): 0, frozenset([1,2,3]): 0}
    c = check(notflag3, 3, brute_flag=True)
    print("control boundary of a tetrahedron (not flag):", c)
    expect(not c[5], "tetrahedron control")

    # A. Proposition 2
    nA = 0
    for B in range(2, 8):
        for T in list(range(1, 41)) + [57, 64, 99, 100, 151]:
            g = base_graph(B, T)
            n, f, L, cons, ol, fl = check(g, 2)
            reg = len({v for F in g for v in F if v[0] == 'r'})
            hub = len({v for F in g for v in F if v[0] == 'h'})
            expect(cons and ol and L == T, "Prop 2 not 1-layered with T layers: B=%d T=%d" % (B, T))
            expect(n <= T / 2 + T / (2 * B) + 2 * B, "Prop 2 vertex bound B=%d T=%d n=%d" % (B, T, n))
            expect(reg <= T // 2 + 2 * B - 1 and hub <= (T - 1) // (2 * B) + 1, "Prop 2 exact counts B=%d T=%d" % (B, T))
            expect(f <= (2 * B - 1) * n, "Prop 2 edge bound B=%d T=%d" % (B, T))
            nA += 1
    print("A. Proposition 2: %d pairs (B, T) checked: 1-layered, exactly T layers, vertex and edge bounds" % nA)

    # B. Theorem 3 = blow-up of Proposition 2 with q = 2
    grid = [(2, 5, 1), (2, 5, 2), (2, 5, 4), (2, 12, 3), (3, 9, 2), (3, 9, 5), (3, 20, 4), (4, 13, 3), (4, 13, 7), (5, 30, 6), (2, 1, 3), (3, 2, 4)]
    if mode == 'full':
        grid += [(3, 71, 29)]
    for B, T, s in grid:
        g = base_graph(B, T)
        n, f, _ = counts(g)
        F3 = blowup(g, 2, s)
        m, mem, L, cons, ol, fl = check(F3, 3, brute_flag=(len(F3) <= 3000))
        nb, bok = blocks_ok(F3)
        expect(cons and ol and fl, "blow-up not flag 1-layered: %s" % ((B, T, s),))
        expect(L == s * (T + 1) - 1 and m == n * s + f, "blow-up counts: %s" % ((B, T, s),))
        expect(L <= 2 * m - 5, "known upper bound 2m-5 violated?! %s" % ((B, T, s),))
        expect(bok, "block argument fails on %s" % ((B, T, s),))
        print("B. B=%d T=%3d s=%2d: %5d vertices, %7d triples, %5d layers; conjectured bound %5d; flag %s, 1-layered %s; layers/vertices %.3f; %d blocks, block inequalities %s"
              % (B, T, s, m, mem, L, m - 2, fl, ol, L / m, nb, bok))

    # C. Theorem 1 on other bases, ranks 1, 2, 3 (bases need not be flag)
    rng = random.Random(20261129)
    nC = 0
    bases = [("K4 labelling", K4, 2)]
    bases.append(("five singletons, one per layer", {frozenset([v]): v for v in range(5)}, 1))
    bases.append(("singletons, two in a layer", {frozenset([0]): 0, frozenset([1]): 0, frozenset([2]): 1}, 1))
    bases.append(("cone over the K4 labelling", cone(K4), 3))
    bases.append(("blow-up of K4 with s = 2 (flag triples)", blowup(K4, 2, 2), 3))
    for (n, r, members, t) in [(5, 2, 6, 4), (5, 2, 7, 5), (6, 2, 8, 5), (6, 2, 9, 6), (5, 3, 5, 3), (6, 3, 7, 4), (6, 3, 8, 5), (6, 4, 6, 3)]:
        for rep in range(6):
            b = random_one_layered(rng, n, r, members, t)
            if b is not None:
                bases.append(("random rank %d on %d vertices, %d members, %d layers" % (r, n, members, t), b, r))
    for name, b, q in bases:
        n, f, t = counts(b)
        cb = check(b, q)
        expect(cb[3] and cb[4], "base is not 1-layered: " + name)
        for s in ([1, 2, 3, 4, 6] if q <= 2 else [1, 2, 3]):
            if f * s ** q > 60000: continue
            Fb = blowup(b, q, s)
            m, mem, L, cons, ol, fl = check(Fb, q + 1, brute_flag=(len(Fb) <= 2000))
            expect(cons and ol and fl, "Theorem 1 fails: %s, s=%d" % (name, s))
            expect(m == n * s + f and L == s * (t + q - 1) - q + 1, "Theorem 1 counts: %s, s=%d: %s" % (name, s, (m, L)))
            nC += 1
    print("C. Theorem 1: %d blow-ups of %d bases (ranks 1 to 4, most of them not flag): all flag, 1-layered, with n*s+f vertices and s(t+q-1)-q+1 layers" % (nC, len(bases)))
    print("   random bases found: %d" % (len(bases) - 5))

    # D. Corollary 5: cones; the smallest counterexample for r = 4 that this gives
    F3 = blowup(K4, 2, 6)
    F4 = cone(F3)
    c3, c4 = check(F3, 3, brute_flag=True), check(F4, 4, brute_flag=True)
    print("D. K4 blow-up with s = 6:", c3, " its cone:", c4, " bound for r = 4, m = 31: 28")
    expect(c3 == (30, 216, 29, True, True, True) and c4 == (31, 216, 29, True, True, True), "cone")
    c5 = check({F | {('apex2',)}: t for F, t in F4.items()}, 5)
    print("   double cone (r = 5, m = 32, bound 28):", c5)
    expect(c5[2] == 29 and c5[3] and c5[4] and c5[5], "double cone")

    # F. the arithmetic of Theorem 3, on the true sizes
    print("F. Theorem 3 with B = ceil(m^(1/4)), s = B^2, T the largest with g(T) <= m:")
    for m in [2000, 10**4, 10**5, 10**6, 10**7] + ([10**8] if mode == 'full' else []):
        B = math.ceil(m ** 0.25)
        while (B - 1) ** 4 >= m: B -= 1
        while B ** 4 < m: B += 1
        s = B * B
        g_ = lambda T: (T / 2 + T / (2 * B) + 2 * B) * (s + 2 * B - 1)
        T = 0
        while g_(T + 1) <= m: T += 1
        if T < 1:
            print("   m=%d: g(1) > m, the proof says 'for large m'" % m); continue
        gr = base_graph(B, T)
        n, f, _ = counts(gr)
        verts, lay = n * s + f, s * (T + 1) - 1
        lower = 2 * m - 6 * m / B - 4 * B ** 3 - 8 * B ** 2 - 1
        expect(verts <= m, "Theorem 3: more than m vertices at m=%d" % m)
        expect(lay >= lower, "Theorem 3: inequality fails at m=%d" % m)
        print("   m=%9d: B=%3d s=%5d T=%6d, base n=%6d f=%8d -> %9d vertices (<= m), %10d layers; 2m - layers = %9d; claimed lower bound %.0f; layers/m = %.4f; m^(3/4) = %.0f"
              % (m, B, s, T, n, f, verts, lay, 2 * m - lay, lower, lay / m, m ** 0.75))
    for (B, T, s, wantL, wantV) in [(4, 151, 55, 8359, 6216), (40, 3200, 1600, 5121599, 2879960)]:
        n, f, _ = counts(base_graph(B, T))
        print("   example B=%d T=%d s=%d: %d layers on %d vertices (PROOF.md says %d on %d)" % (B, T, s, s * (T + 1) - 1, n * s + f, wantL, wantV))
        expect((s * (T + 1) - 1, n * s + f) == (wantL, wantV), "example sizes")
    print("ALL OK" if bad == 0 else "%d FAILURES" % bad)

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'quick')
