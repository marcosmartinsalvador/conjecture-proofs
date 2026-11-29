"""Independent test of the steps of PROOF.md (Lemmas 1 to 7, Proposition 8 with its
numbered equations and its vanishing claims), written from the text of the proof and
from the definitions, without the programs in the folder above.

usage: python3 rv_steps.py n            n <= 4: all a, all orderings with a simple root last
       python3 rv_steps.py n A O [seed] A random sequences a, O random orderings per k
"""
import sys, random, itertools, heapq
from rv_core import *

n = int(sys.argv[1])
rng = random.Random(int(sys.argv[4]) if len(sys.argv) > 4 else 11)
G = QBG(n)
P = G.P
N = n * (n - 1) // 2
fail = {}
seen = {}


def chk(name, ok):
    fail.setdefault(name, 0)
    seen[name] = seen.get(name, 0) + 1
    if not ok:
        fail[name] += 1


def s_root(k, b):
    """s_k applied to the root (i,j) (0-indexed positions), k = 0-indexed simple reflection"""
    f = lambda x: k + 1 if x == k else (k if x == k + 1 else x)
    i, j = f(b[0]), f(b[1])
    return (min(i, j), max(i, j))


def s_coweight(k, lam):
    pair = 2 * lam[k] - (lam[k - 1] if k > 0 else 0) - (lam[k + 1] if k + 1 < n - 1 else 0)
    l2 = list(lam)
    l2[k] -= pair
    return tuple(l2)


def pairing(k, lam):
    return 2 * lam[k] - (lam[k - 1] if k > 0 else 0) - (lam[k + 1] if k + 1 < n - 1 else 0)


def omega(w, k):
    return tbg_weight(w, k, k + 1)


# ------------------------------------------------------------ Lemma 1 and Lemma 2
for w in P:
    for i in range(n):
        for j in range(i + 1, n):
            chk("L1  weight of every TBG edge w -> w t_ij is wt(w, w t_ij)",
                tbg_weight(w, i, j) == G.wt(w, swap(w, i, j)))
# Lemma 2, first part, for ALL paths of the tilted Bruhat graph: least k-th coordinate
for u in P:
    for k in range(n - 1):
        best = {u: 0}
        pq = [(0, u)]
        while pq:
            d, x = heapq.heappop(pq)
            if d > best[x]:
                continue
            for i in range(n):
                for j in range(i + 1, n):
                    y = swap(x, i, j)
                    nd = d + tbg_weight(x, i, j)[k]
                    if nd < best.get(y, 10 ** 9):
                        best[y] = nd
                        heapq.heappush(pq, (nd, y))
        for v in P:
            chk("L2a every TBG path from u to v has weight >= wt(u,v)", best[v] == G.wt(u, v)[k])
# Lemma 2, second part, on random walks in the tilted Bruhat graph (any labels)
for _ in range(20000 if n <= 4 else 6000):
    u = rng.choice(P)
    path = [u]
    wtp = zero(n)
    for _ in range(rng.randint(1, 6)):
        i, j = sorted(rng.sample(range(n), 2))
        wtp = vadd(wtp, tbg_weight(path[-1], i, j))
        path.append(swap(path[-1], i, j))
    v = path[-1]
    minimal = (wtp == G.wt(u, v))
    chain = all(G.l(u, x) + G.l(x, v) == G.l(u, v) for x in path) and \
        all(G.prec_eq(u, v, path[t], path[t + 1]) for t in range(len(path) - 1))
    chk("L2b minimal weight iff consecutive vertices increase in [u,v]", minimal == chain)
    if minimal:
        chk("L2c in a minimal path u_i <= u_j for all i < j",
            all(G.prec_eq(u, v, path[s], path[t]) for s in range(len(path)) for t in range(s, len(path))))

# ------------------------------------------------------------ orderings
if len(sys.argv) > 2:
    AS = [tuple(rng.randint(1, n) for _ in range(n)) for _ in range(int(sys.argv[2]))]
    # sequences with many equal neighbours give more instances of rule (3)
    for _ in range(int(sys.argv[2])):
        r1, r2, cut = rng.randint(1, n), rng.randint(1, n), rng.randint(0, n)
        AS.append(tuple(r1 if i < cut else r2 for i in range(n)))
    AS.append((1,) * n)
    nord = int(sys.argv[3])
    ORDS = {}
    for k in range(n - 1):
        got = []
        tries = 0
        while len(got) < nord:
            tries += 1
            o = random_reflection_ordering(n, rng)
            if o[-1] == (k, k + 1):
                got.append(o)
            elif o[0] == (k, k + 1):
                got.append(o[::-1])
        ORDS[k] = got
    ALLORD = None
else:
    AS = list(itertools.product(range(1, n + 1), repeat=n))
    ALLORD = all_reflection_orderings(n)
    ORDS = {k: [o for o in ALLORD if o[-1] == (k, k + 1)] for k in range(n - 1)}

# Lemma 3 in the form used: the minimal-weight part of the tilted Bruhat graph sums
if ALLORD is not None:
    full = [{} for _ in ALLORD]
    ref = None
    diff_all = 0
    for t, o in enumerate(ALLORD):
        tab = {}
        for u in P:
            for (v, lam), p in tbg_pathsums(n, u, o).items():
                tab[(u, v, lam)] = p
        mw = {(u, v): tab.get((u, v, G.wt(u, v)), ()) for u in P for v in P}
        if ref is None:
            ref, ref_tab = mw, tab
        chk("L3  minimal-weight sum is the same for all reflection orderings", mw == ref)
        if tab != ref_tab:
            diff_all += 1
    print(f"(for information: the sum over ALL weights differs from the first ordering "
          f"for {diff_all} of {len(ALLORD)} orderings)")

tot_inst = {"D": 0, "A1": 0, "A2": 0}
for k in range(n - 1):
    al = (k, k + 1)
    for o in ORDS[k]:
        assert o[-1] == al and is_reflection_ordering(o, n)
        o2 = [al] + [s_root(k, b) for b in o[:-1]]
        chk("L4  (alpha, s beta_1, ..., s beta_{N-1}) is a reflection ordering",
            is_reflection_ordering(o2, n))
        # tables: Gam[x][(y,lam)], F (alpha-free, order o), Gam2, F2 (order o2)
        Gam = {x: tbg_pathsums(n, x, o) for x in P}
        F = {x: tbg_pathsums(n, x, o[:-1]) for x in P}
        Gam2 = {x: tbg_pathsums(n, x, o2) for x in P}
        F2 = {x: tbg_pathsums(n, x, o2[1:]) for x in P}
        s = lambda w: swap(w, k, k + 1)
        acoroot = coroot(n, k, k + 1)
        # Lemma 5, for all x, y and all weights that occur
        for x in P:
            keys = set(Gam[x]) | set(F[x]) | {(s(y), vadd(lam, omega(y, k))) for (y, lam) in F[x]}
            for (y, lam) in keys:
                rhs = padd(F[x].get((y, lam), ()),
                           pshift(F[x].get((s(y), vsub(lam, omega(s(y), k))), ())))
                chk("L5a Gamma[lam] = F_{x,y}[lam] + z F_{x,ys}[lam - omega(ys)]",
                    Gam[x].get((y, lam), ()) == rhs)
            keys = set(Gam2[x]) | set(F2[x]) | {(y, vadd(lam, omega(x, k))) for (y, lam) in F2[s(x)]}
            for (y, lam) in keys:
                rhs = padd(F2[x].get((y, lam), ()),
                           pshift(F2[s(x)].get((y, vsub(lam, omega(x, k))), ())))
                chk("L5b Gamma'[lam] = F'_{x,y}[lam] + z F'_{xs,y}[lam - omega(x)]",
                    Gam2[x].get((y, lam), ()) == rhs)
            img = {(s(y), s_coweight(k, lam)): p for (y, lam), p in F[x].items()}
            chk("L5c F'_{xs,ys}[s lam] = F_{x,y}[lam]", img == F2[s(x)])

        def Pmin(table, x, y):
            return table[x].get((y, G.wt(x, y)), ())

        for a in AS:
            if a[k] != a[k + 1]:
                continue
            r = a[k]
            b = lambda w: (1 if w[k] < r else 0) - (1 if w[k + 1] < r else 0)
            for v in P:
                if k not in des_a(v, a):
                    continue
                vs = s(v)
                for u in P:
                    if not lesssim(u, v, a):
                        continue
                    us = s(u)
                    d = G.wt(u, v)
                    L = G.l(u, v)
                    sd = s_coweight(k, d)
                    chk("L3' P^< = P^<' for (u,v)", Pmin(Gam, u, v) == Pmin(Gam2, u, v))
                    chk("L6i <alpha, d> = b(v) - b(u)", pairing(k, d) == b(v) - b(u))
                    chk("L7i vs <~_a v, wt(vs,v) = omega(vs), l_a(vs) = l_a(v) - 1",
                        lesssim(vs, v, a) and G.wt(vs, v) == omega(vs, k)
                        and l_a(vs, a) == l_a(v, a) - 1 and G.l(vs, v) == 1)
                    chk("(1) P_{u,v} = F_{u,v}[d] + z F_{u,vs}[d - omega(vs)]",
                        Pmin(Gam, u, v) == padd(F[u].get((v, d), ()),
                                                pshift(F[u].get((vs, vsub(d, omega(vs, k))), ()))))
                    bu = tuple(b(u) * c for c in acoroot)
                    chk("(2) s d = d - omega(vs) + b(u) alpha^vee",
                        sd == vadd(vsub(d, omega(vs, k)), bu))
                    if k in des_a(u, a):
                        tot_inst["D"] += 1
                        chk("L6iii (descent) b(u) alpha^vee = alpha^vee - omega(u)",
                            bu == vsub(acoroot, omega(u, k)))
                        chk("(3) s d = d - omega(vs) + omega(us)",
                            sd == vadd(vsub(d, omega(vs, k)), omega(us, k)))
                        chk("L7ii us <~_a vs", lesssim(us, vs, a))
                        chk("L6ii wt(us,vs) = s d", G.wt(us, vs) == sd)
                        chk("D   l(us,vs) = l(u,v)", G.l(us, vs) == L)
                        mu = vadd(omega(us, k), d)
                        chk("(4) wt(us,v) = omega(us) + d, and u in [us,v]",
                            G.wt(us, v) == mu and G.l(us, u) + G.l(u, v) == G.l(us, v))
                        chk("(5) F_{us,v}[d + omega(us)] = F_{u,vs}[d - omega(vs)]",
                            F[us].get((v, mu), ()) == F[u].get((vs, vsub(d, omega(vs, k))), ()))
                        chk("D   P_{us,vs} = F_{u,v}[d] + z F_{us,v}[d + omega(us)]",
                            Pmin(Gam2, us, vs) == padd(F[u].get((v, d), ()), pshift(F[us].get((v, mu), ()))))
                        chk("D   P_{u,v} = P_{us,vs}", Pmin(Gam, u, v) == Pmin(Gam, us, vs))
                    else:
                        chk("L6iii (ascent) b(u) alpha^vee = -omega(u)",
                            bu == tuple(-c for c in omega(u, k)))
                        chk("(6) s d = d - omega(vs) - omega(u)",
                            sd == vsub(vsub(d, omega(vs, k)), omega(u, k)))
                        chk("A   u <~_a vs and us <~_a v (lifting)", lesssim(u, vs, a) and lesssim(us, v, a))
                        chk("A   wt(u,vs) = d - omega(vs), l(u,vs) = l(u,v) - 1",
                            G.wt(u, vs) == vsub(d, omega(vs, k)) and G.l(u, vs) == L - 1)
                        chk("A   F_{u,v}[d - alpha^vee] = 0 (first vanishing claim)",
                            F[u].get((v, vsub(d, acoroot)), ()) == ())
                        Puvs = Pmin(Gam, u, vs)
                        chk("(7) P_{u,vs} = F_{u,vs}[d - omega(vs)]",
                            Puvs == F[u].get((vs, vsub(d, omega(vs, k))), ()))
                        chk("(7) P_{u,v} = F_{u,v}[d] + z P_{u,vs}",
                            Pmin(Gam, u, v) == padd(F[u].get((v, d), ()), pshift(Puvs)))
                        if lesssim(us, vs, a):
                            tot_inst["A1"] += 1
                            chk("A1  wt(us,vs) = s d and l(us,vs) = l(u,v) - 2",
                                G.wt(us, vs) == sd and G.l(us, vs) == L - 2)
                            chk("A1  F'_{u,vs}[s d - omega(us)] = 0 (second vanishing claim)",
                                F2[u].get((vs, vsub(sd, omega(us, k))), ()) == ())
                            chk("A1  P_{us,vs} = F_{u,v}[d]", Pmin(Gam2, us, vs) == F[u].get((v, d), ()))
                            chk("A1  P_{u,v} = P_{us,vs} + z P_{u,vs}",
                                Pmin(Gam, u, v) == padd(Pmin(Gam, us, vs), pshift(Puvs)))
                        else:
                            tot_inst["A2"] += 1
                            chk("A2  F_{u,v}[d] = 0 (third vanishing claim)", F[u].get((v, d), ()) == ())
                            chk("A2  P_{u,v} = z P_{u,vs}", Pmin(Gam, u, v) == pshift(Puvs))

print(f"n={n}: sequences a: {len(AS)}; orderings with alpha_k last: "
      f"{ {k + 1: len(v) for k, v in ORDS.items()} }; instances: {tot_inst}")
tot = 0
for name in sorted(fail):
    print(f"{fail[name]:8d} failures in {seen[name]:9d} checks  {name}")
    tot += fail[name]
print("TOTAL FAILURES", tot)
