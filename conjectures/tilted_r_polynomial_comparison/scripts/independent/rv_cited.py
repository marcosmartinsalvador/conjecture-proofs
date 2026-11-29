"""Independent test of the statements the proof takes from the literature (C1 to C6 of
PROOF.md, and the corollaries (W) and (S)), each computed from the definitions.

usage: python3 rv_cited.py n [number of random sequences a, default: all]
"""
import sys, random, itertools, heapq
from rv_core import *

n = int(sys.argv[1])
G = QBG(n)
P = G.P
rng = random.Random(20261129)
if len(sys.argv) > 2:
    AS = [tuple(rng.randint(1, n) for _ in range(n)) for _ in range(int(sys.argv[2]))]
    AS.append((1,) * n)
else:
    AS = list(itertools.product(range(1, n + 1), repeat=n))

fail = {}


def bad(name, cond=True):
    fail.setdefault(name, 0)
    if cond:
        fail[name] += 1


# ---- C1: Postnikov's lemma as stated in GGG Lemma 2.16
for u in P:
    dist, wt = G.bfs(u)
    # (a) all shortest paths have the same weight: weights of shortest paths, by layers
    W = {u: {zero(n)}}
    order = sorted(P, key=lambda x: dist[x])
    for x in order:
        for (y, c, _) in G.E[x]:
            if dist[y] == dist[x] + 1:
                W.setdefault(y, set()).update(vadd(w, c) for w in W[x])
    for v in P:
        bad("C1a all shortest paths from u to v have one weight", W[v] != {wt[v]})
    # (b) every path has weight >= wt(u,v): the least k-th coordinate over all paths
    for k in range(n - 1):
        best = {u: 0}
        pq = [(0, u)]
        while pq:
            d, x = heapq.heappop(pq)
            if d > best[x]:
                continue
            for (y, c, _) in G.E[x]:
                nd = d + c[k]
                if nd < best.get(y, 10 ** 9):
                    best[y] = nd
                    heapq.heappush(pq, (nd, y))
        for v in P:
            bad("C1b every path has weight >= wt(u,v)", best[v] != wt[v][k])
    # (c) the length of a path is determined by its weight (so minimal weight = shortest)
    for v in P:
        bad("C1c l(u,v) = l(v) - l(u) + <2rho, wt(u,v)>",
            dist[v] != inv(v) - inv(u) + 2 * sum(wt[v]))

# ---- C2: the depth formula (GGG Theorem 3.3), Lemma 3.9 and (W)
for u in P:
    for v in P:
        bad("C2a wt(u,v) = depth formula", G.wt(u, v) != depth_weight(u, v))
for k in range(1, n):
    for A in itertools.combinations(range(1, n + 1), k):
        for B in itertools.combinations(range(1, n + 1), k):
            dp = depth(A, B, n)
            for r in range(1, n + 1):
                Nr = lambda X: sum(1 for x in X if x < r)
                through = (Nr(A) - Nr(B) == -dp)
                bad("C2b Lemma 3.9: A <=_r B iff the path is lowest at x = r",
                    gale_le(A, B, r, n) != through)
                if gale_le(A, B, r, n):
                    bad("C2c (W): depth = N_r(B) - N_r(A)", dp != Nr(B) - Nr(A))
                # initial-segment form of the Gale order used in Lemma 7
                segs_ok = all(
                    sum(1 for x in A if key_r(x, r, n) < m) >= sum(1 for x in B if key_r(x, r, n) < m)
                    for m in range(1, n + 1))
                bad("C2d initial-segment form of <=_r", segs_ok != gale_le(A, B, r, n))

# ---- C4 (existence): for all u, v some a with u <~_a v
for u in P:
    for v in P:
        some_a(u, v, min)
        some_a(u, v, max)

# ---- statements that involve a
cnt = 0
for a in AS:
    da = {w: set(des_a(w, a)) for w in P}
    la = {w: l_a(w, a) for w in P}
    J = jumps(a)
    if J:
        fa = flatten(a)
        bad("C6a flatten removes exactly one jump", len(jumps(fa)) != len(J) - 1)
    rel = {(u, v) for u in P for v in P if lesssim(u, v, a)}
    for u in P:
        for v in P:
            bad("C3a Corollary 3.11 agrees with Definition 3.8",
                lesssim_def(u, v, a) != ((u, v) in rel))
    # partial order
    for (u, v) in rel:
        bad("C3b antisymmetry", u != v and (v, u) in rel)
    up = {}
    for (u, v) in rel:
        up.setdefault(u, []).append(v)
    for (u, v) in rel:
        for w in up.get(v, ()):
            bad("C3c transitivity", (u, w) not in rel)
    for (u, v) in rel:
        cnt += 1
        bad("C3d l(u,v) = l_a(v) - l_a(u)", G.l(u, v) != la[v] - la[u])
        I = set(G.interval(u, v))
        J2 = {w for w in P if (u, w) in rel and (w, v) in rel}
        bad("C4 w in [u,v] iff u <~_a w <~_a v", I != J2)
        for x in I:
            for y in I:
                if G.prec_eq(u, v, x, y):
                    bad("S  x <= y in [u,v] implies x <~_a y", (x, y) not in rel)
        for i in da[v]:
            if i not in da[u]:  # i in Asc_a(u), as a_i = a_{i+1}
                us = swap(u, i, i + 1)
                vs = swap(v, i, i + 1)
                bad("C5 lifting", (us, v) not in rel or (u, vs) not in rel)
        if J:
            jm = J[0]
            ext = list(a) + [1]
            I1 = cyc(a[0], ext[jm], n)

            def flattenable(w):
                flags = [w[i] in I1 for i in range(jm)]
                return all(not (flags[i + 1] and not flags[i]) for i in range(jm - 1))

            if flattenable(v):
                bad("C6b Lemma 3.31: u <~_flatten(a) v and u flattenable",
                    not lesssim(u, v, fa) or not flattenable(u))
            if not da[v] and u != v:
                bad("C6c Des_a(v) empty implies v flattenable (step (4) of section 4)",
                    not flattenable(v))
        else:
            bad("C6d no jumps and Des_a(v) empty implies u = v", not da[v] and u != v)

print(f"n={n}: sequences a tested: {len(AS)}; comparable triples (u,v,a): {cnt}")
tot = 0
for k in sorted(fail):
    print(f"{fail[k]:8d} failures  {k}")
    tot += fail[k]
print("TOTAL FAILURES", tot)
