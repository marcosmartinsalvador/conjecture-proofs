#!/usr/bin/env python3
"""Independent exhaustive check of good colourings of T(beta) = triangulation / G_beta.

Usage: python3 s4check.py A B        (one beta = (A, B))
       python3 s4check.py --nmax M    (all 0<=a<=b, N<=M)

Coordinates (x, y) = x + y*alpha, alpha = exp(i pi/3).
Colour of face 0 is fixed to black (colour swap preserves goodness and every
checked quantity), so counts are up to colour swap; the total is twice that.
"""
import sys, time
from collections import deque
from math import gcd

UNITS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def mul(p, q):
    x, y = p; u, v = q
    return (x * u - y * v, x * v + y * u + y * v)


def omega(p):
    x, y = p
    return (-x - y, x)


def hexn(p):
    x, y = p
    return max(abs(x), abs(y), abs(x + y))


def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a // b) * t)


class Lattice:
    def __init__(self, v1, v2):
        p1, q1 = v1; p2, q2 = v2
        g, u, w = egcd(p1, p2)
        w1 = (u * p1 + w * p2, u * q1 + w * q2)
        if g == 0:
            raise ValueError
        w2 = ((p2 // g) * p1 - (p1 // g) * p2, (p2 // g) * q1 - (p1 // g) * q2)
        assert w2[0] == 0
        if w1[0] < 0:
            w1 = (-w1[0], -w1[1])
        r = abs(w2[1])
        assert r > 0
        self.g = w1[0]; self.r = r; self.s = w1[1] % r
        self.det = abs(p1 * q2 - p2 * q1)
        assert self.g * self.r == self.det
        self.v1, self.v2 = v1, v2

    def reduce(self, p):
        x, y = p
        m = x // self.g
        x -= m * self.g; y -= m * self.s
        return (x, y % self.r)


def build(a, b):
    beta = (a, b)
    N = a * a + a * b + b * b
    one_minus_w = (2, -1)
    v1 = mul(one_minus_w, beta)
    v2 = omega(v1)
    lam = Lattice(v1, v2)
    assert lam.det == 3 * N

    def canon(points):
        best = None
        pts = list(points)
        for k in range(3):
            for anchor in range(len(pts)):
                ra = lam.reduce(pts[anchor])
                tx, ty = ra[0] - pts[anchor][0], ra[1] - pts[anchor][1]
                c = tuple(sorted((x + tx, y + ty) for (x, y) in pts))
                if best is None or c < best:
                    best = c
            pts = [omega(p) for p in pts]
        return best

    def up(x, y):
        return ((x, y), (x + 1, y), (x, y + 1))

    def down(x, y):
        return ((x + 1, y), (x, y + 1), (x + 1, y + 1))

    R = 3 * (a + b) + 4
    face_id = {}
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            for tri in (up(x, y), down(x, y)):
                c = canon(tri)
                if c not in face_id:
                    face_id[c] = len(face_id)
    F = len(face_id)
    assert F == 2 * N, (F, N)

    vcache = {}

    def vid(p):
        c = canon([p])
        if c not in vcache:
            vcache[c] = len(vcache)
        return vcache[c]

    ecache = {}

    def eid(p, q):
        c = canon([p, q])
        if c not in ecache:
            ecache[c] = len(ecache)
        return ecache[c]

    def fid(tri):
        return face_id[canon(tri)]

    # faces around plane point p: six triangles
    def faces_around(p):
        x, y = p
        return [up(x, y), up(x - 1, y), up(x, y - 1), down(x - 1, y), down(x, y - 1), down(x - 1, y - 1)]

    def stab(p):
        # order of stabiliser of p in G_beta: is omega*p + t = p for some t in Lam
        q = omega(p)
        return 3 if lam.reduce((p[0] - q[0], p[1] - q[1])) == (0, 0) else 1

    # enumerate vertices / edges via points in region
    vert_rep = {}
    edge_rep = {}
    for x in range(-R, R + 1):
        for y in range(-R, R + 1):
            v = vid((x, y))
            vert_rep.setdefault(v, (x, y))
            for u in UNITS:
                e = eid((x, y), (x + u[0], y + u[1]))
                edge_rep.setdefault(e, ((x, y), (x + u[0], y + u[1])))
    V = len(vert_rep); E = len(edge_rep)
    assert V == N + 2 and E == 3 * N, (V, E, N)

    # vertex data
    corners = []  # per vertex: dict face->mult
    vdeg = []
    vedges = []  # per vertex: dict edge->mult (edge-ends)
    for v in range(V):
        p = vert_rep[v]
        s = stab(p)
        cnt = {}
        for tri in faces_around(p):
            f = fid(tri)
            cnt[f] = cnt.get(f, 0) + 1
        for f in cnt:
            assert cnt[f] % s == 0
            cnt[f] //= s
        corners.append(cnt)
        vdeg.append(sum(cnt.values()))
        ec = {}
        for u in UNITS:
            e = eid(p, (p[0] + u[0], p[1] + u[1]))
            ec[e] = ec.get(e, 0) + 1
        for e in ec:
            assert ec[e] % s == 0
            ec[e] //= s
        vedges.append(ec)
    cones = [vid((0, 0)), vid(beta), vid((-a, -b))]
    assert len(set(cones)) == 3
    for v in range(V):
        if v in cones:
            assert vdeg[v] == 2, (v, vdeg[v])
        else:
            assert vdeg[v] == 6
    # edge data: endpoints and side faces
    eends = []
    esides = []
    for e in range(E):
        p, q = edge_rep[e]
        eends.append((vid(p), vid(q)))
        d = (q[0] - p[0], q[1] - p[1])
        # third vertices of the two triangles on the edge: p + rot(+-60)(d)
        i = UNITS.index(d)
        t1 = (p[0] + UNITS[(i + 1) % 6][0], p[1] + UNITS[(i + 1) % 6][1])
        t2 = (p[0] + UNITS[(i - 1) % 6][0], p[1] + UNITS[(i - 1) % 6][1])
        esides.append((fid((p, q, t1)), fid((p, q, t2))))
    # sanity: each face has 3 edge-sides
    side_cnt = [0] * F
    for s1, s2 in esides:
        side_cnt[s1] += 1; side_cnt[s2] += 1
    assert all(c == 3 for c in side_cnt)
    # sanity: total corners = 3F
    assert sum(vdeg) == 3 * F

    # adjacency and distances
    adj = [[] for _ in range(V)]
    for (u, w) in eends:
        adj[u].append(w); adj[w].append(u)

    def bfs(s):
        d = [-1] * V; d[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if d[w] < 0:
                    d[w] = d[u] + 1; dq.append(w)
        return d
    dist = [bfs(c) for c in cones]

    # h_Lam
    hl = min(hexn((i * v1[0] + j * v2[0], i * v1[1] + j * v2[1]))
             for i in range(-12, 13) for j in range(-12, 13) if (i, j) != (0, 0))

    # rays
    lifts = [(0, 0), beta, (-a, -b)]
    rings = []  # (cone index, r, edge list, ray-edge set)
    for ci, X in enumerate(cones):
        r = 0
        while 2 * (r + 1) < hl and r + 1 < a + b:
            ring = [e for e in range(E)
                    if {dist[ci][eends[e][0]], dist[ci][eends[e][1]]} == {r, r + 1}]
            x0 = lifts[ci]
            rays = set()
            for u in UNITS:
                p = (x0[0] + r * u[0], x0[1] + r * u[1])
                q = (p[0] + u[0], p[1] + u[1])
                rays.add(eid(p, q))
            assert len(rays) == 2, ("ray classes", beta, ci, r, rays)
            assert rays <= set(ring), ("rays not in ring", beta, ci, r)
            rings.append((ci, r, ring, frozenset(rays)))
            r += 1
    assert len(ecache) == E and len(vcache) == V
    return dict(N=N, F=F, V=V, E=E, corners=corners, vdeg=vdeg, vedges=vedges, cones=cones,
                eends=eends, esides=esides, dist=dist, hl=hl, rings=rings)


class Fail(Exception):
    pass


def check_beta(a, b, log):
    t0 = time.time()
    T = build(a, b)
    N, F, V, E = T['N'], T['F'], T['V'], T['E']
    corners, vdeg, cones = T['corners'], T['vdeg'], T['cones']
    eends, esides, dist = T['eends'], T['esides'], T['dist']
    vedges = T['vedges']
    coneset = set(cones)
    # item 7
    for i in range(3):
        for j in range(3):
            if i != j and dist[i][cones[j]] != a + b:
                raise Fail(f"item7 beta={(a,b)} d(cone{i},cone{j})={dist[i][cones[j]]} != {a+b}")
    # item 9(i)
    if a == 1 and b >= 1:
        for v in range(V):
            if v not in coneset:
                s = dist[0][v] + dist[1][v] + dist[2][v]
                if s != 2 * b + 1:
                    raise Fail(f"item9i beta={(a,b)} vertex {v} dA+dB+dC={s} != {2*b+1}")

    # backtracking order: BFS on dual graph
    fadj = [[] for _ in range(F)]
    for s1, s2 in esides:
        if s1 != s2:
            fadj[s1].append(s2); fadj[s2].append(s1)
    order = []; seen = [False] * F
    dq = deque([0]); seen[0] = True
    while dq:
        f = dq.popleft(); order.append(f)
        for g in fadj[f]:
            if not seen[g]:
                seen[g] = True; dq.append(g)
    assert len(order) == F
    fverts = [[] for _ in range(F)]
    for v in range(V):
        for f, m in corners[v].items():
            fverts[f].append((v, m))
    allowed = [{1} if v in coneset else {0, 3, 6} for v in range(V)]
    # feasibility table: ok[v][(blk, rem)]
    blk = [0] * V; rem = list(vdeg)
    col = [0] * F

    stats = dict(count=0, minf=None, eq=False, fhist={})
    rings = T['rings']
    bound9 = None
    if a == 1 and b >= 1:
        n = b
        bound9 = (9 * n + 3) / 2 if n % 2 == 1 else (9 * n + 4) / 2

    def feasible(v):
        bk = blk[v]; rm = rem[v]
        for t in allowed[v]:
            if bk <= t <= bk + rm:
                return True
        return False

    def verify():
        # item 1
        nb = sum(col)
        if nb != N:
            raise Fail(f"item1 beta={(a,b)} black={nb} N={N} col={col}")
        fold = [col[s1] != col[s2] for (s1, s2) in esides]
        f = sum(fold)
        if (f - N) % 2:
            raise Fail(f"item2 beta={(a,b)} f={f} N={N} col={col}")
        # item 3
        fdeg = [0] * V
        for e in range(E):
            if fold[e]:
                u, w = eends[e]
                fdeg[u] += 1; fdeg[w] += 1
        for v in range(V):
            if fdeg[v] % 2:
                raise Fail(f"item3 beta={(a,b)} vertex {v} fold-ends={fdeg[v]} col={col}")
        for c in cones:
            for e in vedges[c]:
                if not fold[e]:
                    raise Fail(f"item3 cone {c} edge {e} not fold beta={(a,b)} col={col}")
        # item 4: K connected
        kv = [v for v in range(V) if fdeg[v] > 0]
        par = list(range(V))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for e in range(E):
            if fold[e]:
                u, w = eends[e]
                ru, rw = find(u), find(w)
                if ru != rw:
                    par[ru] = rw
        if len({find(v) for v in kv}) != 1:
            raise Fail(f"item4 beta={(a,b)} K disconnected col={col}")
        # item 5: regions
        fp = list(range(F))

        def ff(x):
            while fp[x] != x:
                fp[x] = fp[fp[x]]; x = fp[x]
            return x
        for e in range(E):
            if not fold[e]:
                s1, s2 = esides[e]
                r1, r2 = ff(s1), ff(s2)
                if r1 != r2:
                    fp[r1] = r2
        chi = {}
        for x in range(F):
            r = ff(x); chi[r] = chi.get(r, 0) + 1
        for e in range(E):
            if not fold[e]:
                r = ff(esides[e][0]); chi[r] -= 1
        for v in range(V):
            if fdeg[v] == 0:
                regs = {ff(fc) for fc in corners[v]}
                assert len(regs) == 1
                r = regs.pop(); chi[r] += 1
        for r, c in chi.items():
            if c != 1:
                raise Fail(f"item5 beta={(a,b)} region chi={c} col={col}")
        # item 6
        if f < 3 * (a + b):
            raise Fail(f"item6 beta={(a,b)} f={f} < {3*(a+b)} col={col}")
        # item 8
        for (ci, r, ring, rays) in rings:
            fl = [e for e in ring if fold[e]]
            if len(fl) % 2 or len(fl) < 2:
                raise Fail(f"item8 beta={(a,b)} cone{ci} r={r} ring folds={len(fl)} col={col}")
            if len(fl) == 2 and set(fl) != rays:
                raise Fail(f"item8 beta={(a,b)} cone{ci} r={r} two folds not rays {fl} vs {sorted(rays)} col={col}")
        # item 9(ii)
        if bound9 is not None and f < bound9:
            raise Fail(f"item9ii beta={(a,b)} f={f} < {bound9} col={col}")
        stats['count'] += 1
        stats['fhist'][f] = stats['fhist'].get(f, 0) + 1
        if stats['minf'] is None or f < stats['minf']:
            stats['minf'] = f
        if f == 3 * (a + b):
            stats['eq'] = True

    sys.setrecursionlimit(10000)

    def rec(i):
        if i == F:
            verify(); return
        fc = order[i]
        choices = (1,) if i == 0 else (0, 1)
        for c in choices:
            col[fc] = c
            ok = True
            for (v, m) in fverts[fc]:
                rem[v] -= m; blk[v] += c * m
            for (v, m) in fverts[fc]:
                if not feasible(v):
                    ok = False; break
            if ok:
                rec(i + 1)
            for (v, m) in fverts[fc]:
                rem[v] += m; blk[v] -= c * m
        col[fc] = 0

    rec(0)
    dt = time.time() - t0
    res = dict(beta=(a, b), N=N, count=stats['count'], minf=stats['minf'], bound6=3 * (a + b),
               eq=stats['eq'], hl=T['hl'], nrings=len(rings), bound9=bound9,
               fhist=dict(sorted(stats['fhist'].items())), time=round(dt, 2))
    log(repr(res))
    return res


def main():
    out = sys.stdout

    def log(s):
        print(s, flush=True)
    if sys.argv[1] == '--nmax':
        M = int(sys.argv[2])
        betas = sorted(((a, b) for b in range(0, 40) for a in range(0, b + 1)
                        if (a, b) != (0, 0) and a * a + a * b + b * b <= M),
                       key=lambda t: (t[0] ** 2 + t[0] * t[1] + t[1] ** 2, t))
    else:
        betas = [(int(sys.argv[1]), int(sys.argv[2]))]
    for (a, b) in betas:
        try:
            check_beta(a, b, log)
        except Fail as ex:
            log("FAILURE: " + str(ex))
            sys.exit(1)
    log("ALL DONE, no failure")


if __name__ == '__main__':
    main()
