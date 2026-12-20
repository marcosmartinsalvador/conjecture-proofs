#!/usr/bin/env python3
"""Review program (written for the review of the author's proof, 20 December 2026).

Run from the repository root:  python3 conjectures/erdos_579_density/checkers/frame_check.py

Tests, on small random instances, the rule that keeps octahedra out of the construction
(Frame.lean and Build.lean; "Labels that forbid this" on the page).

  right graph R on B   : no triangle, two vertices have at most one common neighbour;
                         every vertex z carries a label S[z], a subset of range(d)
  left vertices        : pairs (i, X), i in range(d), X a subset of B
  left graph           : no triangle, at most one common neighbour, and an edge
                         (i,X)-(j,Y) is allowed only if i != j and neither i nor j lies in
                         banned(X & Y) = { c : some z != z' in X & Y have a common
                         R-neighbour w with c in S[z] & S[w] & S[z'] }
  cross edges          : (i,X) -- z   exactly when z in X and i in S[z]

Claim tested: the whole graph has no octahedron K_{2,2,2} (as a subgraph), whatever the
random choices. Control: with the banned rule switched off, octahedra do appear.
The size rule |X & Y| < t and the independence bounds are not tested here (they only
matter for the count of independent sets, which needs astronomically large graphs).
"""
import itertools, random, sys

def short_free_add(adj, u, v):
    """True if adding edge uv keeps: no triangle, <=1 common neighbour for distinct pairs."""
    if u == v or v in adj[u]:
        return False
    if adj[u] & adj[v]:
        return False                      # triangle
    for x in adj[u]:                      # new common neighbour u for the pair (x, v)
        if adj[x] & adj[v]:
            return False
    for y in adj[v]:                      # new common neighbour v for the pair (y, u)
        if adj[y] & adj[u]:
            return False
    return True

def random_short_free(vertices, allowed, tries, rng):
    adj = {v: set() for v in vertices}
    vs = list(vertices)
    for _ in range(tries):
        u, v = rng.sample(vs, 2)
        if allowed(u, v) and short_free_add(adj, u, v):
            adj[u].add(v); adj[v].add(u)
    return adj

def has_octahedron(n, nb):
    """nb[v] = bitmask of neighbours. Octahedron iff there are a != a', and b != b' in
    N(a) & N(a'), with at least two common neighbours of a, a', b, b'."""
    for a in range(n):
        for a2 in range(a + 1, n):
            m = nb[a] & nb[a2]
            if bin(m).count("1") < 4:
                continue
            ms = [v for v in range(n) if m >> v & 1]
            for b, b2 in itertools.combinations(ms, 2):
                if bin(m & nb[b] & nb[b2]).count("1") >= 2:
                    return True
    return False

def brute_octahedron(n, nb):
    """Definition, literally: six distinct vertices in three pairs, all 12 cross pairs adjacent."""
    A = lambda u, v: nb[u] >> v & 1
    for six in itertools.combinations(range(n), 6):
        a = six[0]
        for a2 in six[1:]:
            rest = [v for v in six if v not in (a, a2)]
            b = rest[0]
            for b2 in rest[1:]:
                c, c2 = [v for v in rest if v not in (b, b2)]
                P = [(a, a2), (b, b2), (c, c2)]
                if all(A(x, y) for p, q in itertools.combinations(P, 2) for x in p for y in q):
                    return True
    return False

def instance(rng, d, nB, nX, sizeX, sizeS, use_ban, left_tries):
    B = list(range(nB))
    S = {z: frozenset(rng.sample(range(d), sizeS)) for z in B}
    R = random_short_free(B, lambda u, v: True, 6 * nB, rng)
    Xs = [frozenset(rng.sample(B, sizeX)) for _ in range(nX)]
    def banned(U):
        out = set()
        for z, z2 in itertools.permutations(U, 2):
            for w in R[z] & R[z2]:
                out |= S[z] & S[w] & S[z2]
        return out
    left = [(i, x) for i in range(d) for x in range(nX)]
    def allowed(p, q):
        (i, x), (j, y) = p, q
        if i == j:
            return False
        if not use_ban:
            return True
        ban = banned(Xs[x] & Xs[y])
        return i not in ban and j not in ban
    L = random_short_free(left, allowed, left_tries, rng)
    idx = {v: k for k, v in enumerate(left)}
    off = len(left)
    n = off + nB
    nb = [0] * n
    def add(u, v):
        nb[u] |= 1 << v; nb[v] |= 1 << u
    for p in left:
        for q in L[p]:
            add(idx[p], idx[q])
    for z in B:
        for w in R[z]:
            add(off + z, off + w)
    cross = 0
    for (i, x) in left:
        for z in Xs[x]:
            if i in S[z]:
                add(idx[(i, x)], off + z); cross += 1
    return n, nb, cross

def main():
    rng = random.Random(579)
    # 1. the fast detector agrees with the literal definition on small random graphs
    for _ in range(300):
        n = 9
        nb = [0] * n
        for u, v in itertools.combinations(range(n), 2):
            if rng.random() < 0.72:
                nb[u] |= 1 << v; nb[v] |= 1 << u
        assert has_octahedron(n, nb) == brute_octahedron(n, nb)
    print("detector agrees with the literal definition on 300 random 9-vertex graphs")
    # 2. the rule keeps octahedra out
    runs = 400
    tot_cross = 0
    for r in range(runs):
        d = rng.choice([4, 5, 6]); nB = rng.choice([8, 10, 12])
        n, nb, cross = instance(rng, d, nB, nX=rng.choice([4, 6]), sizeX=nB // 2 + 1,
                                sizeS=d - 1 - (d > 4), use_ban=True, left_tries=400)
        tot_cross += cross
        assert not has_octahedron(n, nb), ("octahedron found with the rule on", r)
    print(f"{runs} random instances with the rule: no octahedron (average {tot_cross / runs:.0f} cross edges)")
    # 3. control: without the rule octahedra appear
    found = 0
    for r in range(runs):
        d = rng.choice([4, 5, 6]); nB = rng.choice([8, 10, 12])
        n, nb, cross = instance(rng, d, nB, nX=rng.choice([4, 6]), sizeX=nB // 2 + 1,
                                sizeS=d - 1 - (d > 4), use_ban=False, left_tries=400)
        found += has_octahedron(n, nb)
    print(f"control, rule switched off: octahedron in {found} of {runs} instances")
    assert found > 0
    print("OK")

if __name__ == "__main__":
    main()
