"""Checks for Theorem 2 of ../PROOF.md: beta = 1 + n alpha.
 (P) d_A + d_B + d_C = 2n+1 at every non-cone vertex, = 2n+2 at the cone points;
 (M) with the ring family F = {Ring_X(r): X cone point, 0 <= r <= n-1}: every edge lies in at most 2 rings of F,
     the six edges at the cone points in exactly 1;
 (R) the ray edge of X toward Y at radius r (1 <= r <= n-1) lies in Ring_Y(n-r) and is not a ray edge of (Y, n-r);
     ray edges of different (X, r) are different (H1);
 (B) the bound: f >= (9n+3)/2 (n odd), (9n+4)/2 (n even), rounded up to an odd number;
 and on every stored colouring of 1 + n alpha: the ring lemma, the clean-pair rule, and 2f >= sum_F |K cap ring| + 6.
    python3 check_45.py NMAX
"""
import sys, os, json
from collections import Counter
from qgraph import Q, hexnorm, U


def ray_edges(q, X, r):
    p = q.verts[X]
    out = set()
    for d in range(6):
        m = (2 * p[0] + (2 * r + 1) * U[d][0], 2 * p[1] + (2 * r + 1) * U[d][1])
        out.add(q.eid[q.canon(m, 2)])
    assert len(out) == 2
    return sorted(out)


def bound(n):
    b = (9 * n + 3) // 2 if n % 2 else (9 * n + 4) // 2
    return b if b % 2 == 1 else b + 1


def family(n):
    q = Q(1, n)
    dist = {X: q.bfs(X) for X in q.cone}
    # (P)
    for v in range(len(q.verts)):
        s = sum(dist[X][v] for X in q.cone)
        assert s == (2 * n + 2 if v in q.cone else 2 * n + 1), (n, v, s)
    # rings
    rings = {}
    for X in q.cone:
        for r in range(n):
            rings[(X, r)] = [e for e, (i, j) in enumerate(q.ends) if {dist[X][i], dist[X][j]} == {r, r + 1}]
    mult = Counter(e for ring in rings.values() for e in ring)
    assert max(mult.values()) <= 2
    cone_edges = {e for X in q.cone for e in q.inc[X]}
    assert len(cone_edges) == 6 and all(mult[e] == 1 for e in cone_edges)
    # (R): identify which ray of X points to which Y via the Y-levels
    rays = {}
    for X in q.cone:
        for r in range(n):
            for e in ray_edges(q, X, r):
                assert e not in rays
                rays[e] = (X, r)
    pairs = []
    for e, (X, r) in rays.items():
        i, j = q.ends[e]
        if r == 0:
            continue          # cone edge: levels n, n+1 for both other cone points, outside the family
        others = [Y for Y in q.cone if Y != X]
        radial = [Y for Y in others if dist[Y][i] != dist[Y][j]]
        assert len(radial) == 1, (n, X, r, radial)
        Y = radial[0]
        Z = [W for W in others if W != Y][0]
        assert {dist[Y][i], dist[Y][j]} == {n + 1 - r, n - r}
        assert dist[Z][i] == dist[Z][j]
        if r >= 1:
            assert e in rings[(Y, n - r)] and rays.get(e) == (X, r)
            pairs.append(((X, r), (Y, n - r)))
    return q, dist, rings, mult, rays, pairs


def colourings(fams):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from tri import T
    from check_topo import entries
    HERE = os.path.dirname(os.path.abspath(__file__))
    roots = [os.path.join(HERE, 'colourings')]
    cnt = 0
    for root in roots:
        for d, _, fs in sorted(os.walk(root)):
            for fn in sorted(fs):
                if not fn.endswith('.json'):
                    continue
                try:
                    obj = json.load(open(os.path.join(d, fn)))
                except Exception:
                    continue
                for ent in entries(obj):
                    if not ent.get('col') or ent['beta'][0] != 1 or ent['beta'][1] not in fams:
                        continue
                    n = ent['beta'][1]
                    q, dist, rings, mult, rays, pairs = fams[n]
                    tr = T(1, n)
                    K = q.creases_from_colouring(ent['col'], lambda p: tr.fid[tr.canon(p)])
                    f = len(K)
                    clean = set()
                    tot = 0
                    for key, ring in rings.items():
                        c = sum(1 for e in ring if e in K)
                        tot += c
                        assert c >= 2 and c % 2 == 0
                        if c == 2:
                            assert all(rays.get(e, (None,))[0] == key[0] and rays[e][1] == key[1] for e in ring if e in K)
                            clean.add(key)
                    for P, Qk in pairs:
                        assert not (P in clean and Qk in clean)
                    assert 2 * f >= tot + 6
                    assert f >= bound(n), (n, f, bound(n))
                    cnt += 1
    print(f'{cnt} stored colourings of 1 + n alpha: ring lemma, clean-pair rule, 2f >= sum + 6 and f >= bound(n) all hold')


if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    fams = {}
    for n in range(1, NMAX + 1):
        fams[n] = family(n)
    print(f'n = 1..{NMAX}: (P) distance-sum identity, (M) multiplicity <= 2, (R) ray facts and H1 all hold')
    print('bounds:', [(n, bound(n)) for n in range(1, 21)])
    colourings(fams)
