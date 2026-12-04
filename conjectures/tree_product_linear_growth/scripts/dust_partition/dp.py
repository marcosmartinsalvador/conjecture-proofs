"""Tests of the elementary steps of PROOF.md (tree_product_linear_growth) on small
instances G_{n,M} with s_0 = c*M, against many explicit tree-partitions.

Written with the proof, 2026-12-03. Computational evidence only.
Usage: python3 dp.py n M c [seed]   (prints a summary; violations listed in full)
"""
import sys, random, math
from collections import deque, defaultdict
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path

def v2(i):
    k = 0
    while i % 2 == 0:
        i //= 2; k += 1
    return k

# ------------------------------------------------------------------ graph
class Atom:
    __slots__ = ("a", "b", "gen", "subs", "idx", "rung")

def build(n, M, c):
    N = 2 ** M
    rho = 3 * N // 2 + 2
    s = [c * M * rho ** g for g in range(n + 1)]
    atoms = []
    def make(gen, start):
        A = Atom(); A.gen = gen; A.a = start; A.subs = []
        atoms.append(A); A.idx = len(atoms) - 1
        if gen == 0:
            A.b = start + s[0]
        else:
            sg = s[gen - 1]
            pos = start + sg
            for i in range(1, N + 1):
                B = make(gen - 1, pos); A.subs.append(B); pos = B.b
                if i < N:
                    assert (2 ** v2(i) * sg) % M == 0
                    pos += 2 ** v2(i) * sg // M
            pos += sg
            A.b = pos
        assert A.b - A.a == s[gen], (A.b - A.a, s[gen])
        return A
    top = make(n, 0)
    S = top.b
    adj = [[] for _ in range(S + 1)]
    for x in range(S):
        adj[x].append(x + 1); adj[x + 1].append(x)
    nv = S + 1
    for A in atoms:
        L = A.b - A.a
        ids = [A.a] + list(range(nv, nv + L - 1)) + [A.b]
        for _ in range(L - 1): adj.append([])
        nv += L - 1
        A.rung = ids
        for u, w in zip(ids, ids[1:]):
            adj[u].append(w); adj[w].append(u)
    return dict(n=n, M=M, c=c, N=N, s=s, atoms=atoms, top=top, S=S, adj=adj, V=nv)

def to_csr(adj):
    r, c = [], []
    for v, nb in enumerate(adj):
        for u in nb: r.append(v); c.append(u)
    return csr_matrix((np.ones(len(r)), (r, c)), shape=(len(adj), len(adj)))

def bfs(adj, src):
    n = len(adj); d = [-1] * n
    q = deque()
    for x in (src if isinstance(src, (list, tuple)) else [src]):
        d[x] = 0; q.append(x)
    while q:
        u = q.popleft()
        for w in adj[u]:
            if d[w] < 0: d[w] = d[u] + 1; q.append(w)
    return d

def growth_ratio(adj, sources=None, chunk=400):
    """max over sources v and r>=1 of |B(v,r)|/r (exact BFS)."""
    csr = to_csr(adj); n = len(adj)
    srcs = list(range(n)) if sources is None else list(sources)
    best = (0, None, None)
    for i in range(0, len(srcs), chunk):
        idx = srcs[i:i + chunk]
        D = shortest_path(csr, unweighted=True, indices=idx).astype(np.int64)
        for row, v in zip(D, idx):
            cnt = np.cumsum(np.bincount(row))
            if len(cnt) < 2: continue
            rr = np.arange(1, len(cnt))
            rat = cnt[1:] / rr
            k = int(np.argmax(rat))
            if rat[k] > best[0]: best = (float(rat[k]), v, k + 1)
    return best

# ------------------------------------------------------------------ graph checks
def graph_checks(G, full_growth=True, rng=None):
    out = {}
    atoms, S, adj = G["atoms"], G["S"], G["adj"]
    # G1 : distances from base sources
    csr = to_csr(adj)
    viol = 0; tested = 0
    srcs = list(range(S + 1)) if S <= 1200 else sorted(rng.sample(range(S + 1), 300))
    rung_pos = {}
    for A in atoms:
        for i, w in enumerate(A.rung[1:-1], start=1): rung_pos[w] = (A, i)
    base = np.arange(S + 1)
    for i in range(0, len(srcs), 200):
        idx = srcs[i:i + 200]
        D = shortest_path(csr, unweighted=True, indices=idx).astype(np.int64)
        for row, x in zip(D, idx):
            tested += S + 1
            viol += int(np.sum(row[:S + 1] != np.abs(base - x)))
            for w, (A, ii) in rung_pos.items():
                tested += 1
                if row[w] != min(ii + abs(A.a - x), (A.b - A.a) - ii + abs(A.b - x)): viol += 1
    out["G1"] = (tested, viol)
    # G2: all intervals with ends at atom ends (exhaustive: shrinking W to the hull of
    # its atoms only lowers |W|)
    ends = sorted(set([A.a for A in atoms] + [A.b for A in atoms]))
    aa = np.array([A.a for A in atoms]); bb = np.array([A.b for A in atoms])
    worst = 0.0; viol = 0; tested = 0
    E = np.array(ends)
    for i, x in enumerate(ends):
        sel = aa >= x
        bs = np.sort(bb[sel]); Ls = (bb[sel] - aa[sel])[np.argsort(bb[sel])]
        cs = np.concatenate([[0], np.cumsum(Ls)])
        ys = E[i + 1:]
        tot = cs[np.searchsorted(bs, ys, side="right")]
        tested += len(ys)
        viol += int(np.sum(tot > 3 * (ys - x)))
        if len(ys): worst = max(worst, float(np.max(tot / (ys - x))))
    out["G2"] = (tested, viol, worst)
    # G3
    pairs = sorted([(A.a, A.b - A.a) for A in atoms] + [(A.b, A.b - A.a) for A in atoms])
    mx = 0; viol = 0; tested = 0; arg = None
    for r in range(1, S + 1):
        es = [e for e, L in pairs if L >= r]
        j = 0
        for i in range(len(es)):
            while es[i] - es[j] > 2 * r: j += 1
            cnt = i - j + 1
            tested += 1
            if cnt > mx: mx = cnt; arg = (r, es[j], es[i])
            if cnt > 6: viol += 1
    out["G3"] = (tested, viol, mx, arg)
    if full_growth:
        out["L1"] = growth_ratio(adj)
    else:
        srcs = list(range(S + 1)) + rng.sample(range(S + 1, G["V"]), min(2000, G["V"] - S - 1))
        out["L1"] = growth_ratio(adj, srcs) + ("sampled",)
    return out

# ------------------------------------------------------------------ tree partitions
class TP:
    def __init__(self, name, phi, tadj):
        self.name = name; self.phi = list(phi); self.tadj = [list(x) for x in tadj]

def verify_tp(G, P):
    tadj = P.tadj; nT = len(tadj)
    ne = sum(len(x) for x in tadj) // 2
    if ne != nT - 1: return "not a tree (edge count)"
    d = bfs(tadj, 0)
    if min(d) < 0: return "not connected"
    es = set()
    for u, nb in enumerate(tadj):
        for w in nb:
            if w == u: return "loop"
            es.add((u, w))
    for u, nb in enumerate(G["adj"]):
        for w in nb:
            a, b = P.phi[u], P.phi[w]
            if a != b and (a, b) not in es: return "edge %d-%d maps to non-adjacent %d,%d" % (u, w, a, b)
    return None

def tree_h(tadj):
    best = growth_ratio(tadj)
    return best

def merge_tree(adj, f, contract=False):
    """Tree-partition from an integer 1-Lipschitz f: nodes are components of G[f>=i]."""
    n = len(adj)
    for u in range(n):
        for w in adj[u]:
            assert abs(f[u] - f[w]) <= 1
    par = list(range(n))
    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    lv = defaultdict(list)
    for v in range(n): lv[f[v]].append(v)
    levels = sorted(lv, reverse=True)
    added = [False] * n
    node_par = []      # parent node id
    node_of_rep = {}   # find-root at current level -> node id
    prev = {}          # node id of components at previous (higher) level, keyed by a rep vertex
    phi = [None] * n
    prev_nodes = []    # list of (rep vertex, node id) for level i+1
    for i in levels:
        for v in lv[i]:
            added[v] = True
            for w in adj[v]:
                if added[w]:
                    ru, rw = find(v), find(w)
                    if ru != rw: par[ru] = rw
        cur = {}
        cur_nodes = []
        reps = [r for r, _ in prev_nodes] + lv[i]
        for r in reps:
            root = find(r)
            if root not in cur:
                cur[root] = len(node_par); node_par.append(None); cur_nodes.append((r, cur[root]))
        for r, nid in prev_nodes:
            node_par[nid] = cur[find(r)]
        for v in lv[i]: phi[v] = cur[find(v)]
        prev_nodes = cur_nodes
    # gaps between levels (f not surjective onto an interval) impossible for connected G
    assert len(prev_nodes) == 1
    nT = len(node_par)
    bagsize = [0] * nT
    for v in range(n): bagsize[phi[v]] += 1
    if contract:
        def up(t):
            while node_par[t] is not None and bagsize[node_par[t]] == 0:
                t = node_par[t]
            return node_par[t]
        newpar = [None] * nT
        for t in range(nT):
            if node_par[t] is not None: newpar[t] = up(t)
        keep = [t for t in range(nT) if bagsize[t] > 0]
        rid = {t: k for k, t in enumerate(keep)}
        tadj = [[] for _ in keep]
        for t in keep:
            if newpar[t] is not None:
                p = rid[newpar[t]]; tadj[rid[t]].append(p); tadj[p].append(rid[t])
        phi = [rid[x] for x in phi]
        return phi, tadj
    tadj = [[] for _ in range(nT)]
    for t in range(nT):
        if node_par[t] is not None:
            tadj[t].append(node_par[t]); tadj[node_par[t]].append(t)
    return phi, tadj

def fold(G):
    S = G["S"]; phi = list(range(S + 1)) + [None] * (G["V"] - S - 1)
    for A in G["atoms"]:
        for i, w in enumerate(A.rung): phi[w] = A.a + i
    tadj = [[] for _ in range(S + 1)]
    for x in range(S): tadj[x].append(x + 1); tadj[x + 1].append(x)
    return phi, tadj

def quotient(G, pinched):
    """identify both ends of each atom in `pinched`; returns (adj', cls)"""
    n = G["V"]; par = list(range(n))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for A in pinched:
        ra, rb = find(A.a), find(A.b)
        if ra != rb: par[ra] = rb
    roots = sorted(set(find(v) for v in range(n)))
    rid = {r: k for k, r in enumerate(roots)}
    cls = [rid[find(v)] for v in range(n)]
    adj2 = [set() for _ in roots]
    for u, nb in enumerate(G["adj"]):
        for w in nb:
            if cls[u] != cls[w]: adj2[cls[u]].add(cls[w])
    return [list(x) for x in adj2], cls

def coarsen(phi, tadj, parity):
    d = bfs(tadj, 0); nT = len(tadj)
    par = [None] * nT
    for t in range(nT):
        for w in tadj[t]:
            if d[w] == d[t] - 1: par[t] = w
    grp = [None] * nT
    for t in range(nT):
        if d[t] % 2 == parity: grp[t] = t
        elif par[t] is not None and d[par[t]] % 2 == parity: grp[t] = par[t]
        else: grp[t] = t   # root when parity==1
    ids = sorted(set(grp)); rid = {g: k for k, g in enumerate(ids)}
    es = set()
    for t in range(nT):
        for w in tadj[t]:
            a, b = rid[grp[t]], rid[grp[w]]
            if a != b: es.add((min(a, b), max(a, b)))
    nadj = [[] for _ in ids]
    for a, b in es: nadj[a].append(b); nadj[b].append(a)
    return [rid[grp[x]] for x in phi], nadj

def random_moves(G, phi, tadj, rng, nmoves):
    phi = list(phi); tadj = [list(x) for x in tadj]
    adj = G["adj"]; V = G["V"]
    for _ in range(nmoves):
        v = rng.randrange(V)
        cand = None
        for w in adj[v]:
            t = phi[w]; cs = set(tadj[t]) | {t}
            cand = cs if cand is None else cand & cs
        cand.discard(phi[v])
        nbn = set(phi[w] for w in adj[v])
        if len(nbn) == 1 and rng.random() < 0.3:
            t = nbn.pop(); new = len(tadj); tadj.append([t]); tadj[t].append(new); phi[v] = new
        elif cand:
            phi[v] = rng.choice(sorted(cand))
    return phi, tadj

def build_partitions(G, rng):
    adj = G["adj"]; S = G["S"]; V = G["V"]; atoms = G["atoms"]; n = G["n"]
    Ps = []
    Ps.append(TP("fold", *fold(G)))
    roots = [0, S // 2, S, rng.randrange(S + 1, V), rng.randrange(S + 1, V)]
    for r in roots:
        f = bfs(adj, r)
        Ps.append(TP("bfs(%d)" % r, *merge_tree(adj, f)))
        Ps.append(TP("bfs(%d)c" % r, *merge_tree(adj, f, contract=True)))
    for r in [0, S // 3]:
        f = [-x for x in bfs(adj, r)]
        Ps.append(TP("layers(%d)" % r, *merge_tree(adj, f, contract=True)))
    for k in range(3):
        rs = rng.sample(range(V), 2 + 2 * k)
        ds = [bfs(adj, r) for r in rs]; off = [rng.randrange(0, 2 * G["s"][0] + 1) for _ in rs]
        f = [min(d[v] + o for d, o in zip(ds, off)) for v in range(V)]
        Ps.append(TP("multiroot%d" % k, *merge_tree(adj, f, contract=True)))
    # excursion-type partitions: height = distance to a set Z of base vertices
    Zs = []
    for gam in range(n):
        Zs.append(("ends%d" % gam, sorted(set([A.a for A in atoms if A.gen == gam] + [A.b for A in atoms if A.gen == gam]))))
    top = G["top"]
    inside = set()
    for B in top.subs: inside.update(range(B.a + 1, B.b))
    Zs.append(("topgaps", [x for x in range(S + 1) if x not in inside]))
    for nm, Z in Zs:
        f = bfs(adj, Z)
        Ps.append(TP("dist[%s]" % nm, *merge_tree(adj, f, contract=True)))
        Ps.append(TP("negdist[%s]" % nm, *merge_tree(adj, [-x for x in f], contract=True)))
    pin_sets = [("gen0", [A for A in atoms if A.gen == 0]),
                ("gen%d" % (n - 1), [A for A in atoms if A.gen == n - 1]),
                ("half", [A for A in atoms if rng.random() < 0.5]),
                ("all-but-top", [A for A in atoms if A.gen < n])]
    for nm, ps in pin_sets:
        adj2, cls = quotient(G, ps)
        for r in [0, S // 2]:
            f2 = bfs(adj2, cls[r])
            phi2, tadj = merge_tree(adj2, f2, contract=True)
            Ps.append(TP("pinch[%s]bfs(%d)" % (nm, r), [phi2[cls[v]] for v in range(V)], tadj))
    base = list(Ps)
    for P in [base[1], base[3], base[-1]]:
        for par in (0, 1):
            Ps.append(TP(P.name + "+coarse%d" % par, *coarsen(P.phi, P.tadj, par)))
    for P in [base[0], base[1], base[-2], base[12]]:
        Ps.append(TP(P.name + "+moves", *random_moves(G, P.phi, P.tadj, rng, 4 * V)))
    return Ps

# ------------------------------------------------------------------ section 4 checks
class Ctx:
    def __init__(self, G, P):
        self.G = G; self.P = P
        t = P.tadj; nT = len(t)
        self.depth = bfs(t, 0)
        self.par = [None] * nT
        for u in range(nT):
            for w in t[u]:
                if self.depth[w] == self.depth[u] - 1: self.par[u] = w
    def path(self, x, y):
        a, b = [x], [y]
        while a[-1] != b[-1]:
            if self.depth[a[-1]] >= self.depth[b[-1]]: a.append(self.par[a[-1]])
            else: b.append(self.par[b[-1]])
        return a + b[-2::-1]

def edges_set(path):
    return set((min(u, w), max(u, w)) for u, w in zip(path, path[1:]))

def section4(G, P, K, g, rng, stats, viols, npi=3):
    C = Ctx(G, P); phi = P.phi; tadj = P.tadj; atoms = G["atoms"]; M = G["M"]
    paths = {A.idx: C.path(phi[A.a], phi[A.b]) for A in atoms}
    # T3
    cnt = defaultdict(int)
    for A in atoms:
        for t in paths[A.idx]: cnt[t] += 1
    stats["T3"][0] += len(tadj)
    m = max(cnt.values()); tight("T3", m, g)
    if m > g: stats["T3"][1] += 1; viols.append(("T3", P.name, "node on %d paths > g=%d" % (m, g)))
    def bump(key, ok, info):
        stats[key][0] += 1
        if not ok:
            stats[key][1] += 1
            if stats[key][1] <= 5: viols.append((key, P.name) + info)
    for A in atoms:
        if A.gen == 0: continue
        PA = paths[A.idx]; L = len(PA) - 1
        if L < 1: continue
        s = G["s"][A.gen - 1]; subs = A.subs; N = len(subs)
        pis = [(0, L)]
        for _ in range(npi):
            i = rng.randrange(0, L); j = rng.randrange(i + 1, L + 1); pis.append((i, j))
        for (i0, j0) in pis:
            pi = PA[i0:j0 + 1]; lp = len(pi) - 1
            pie = edges_set(pi)
            # multi-source BFS for proj and d
            num = {t: k for k, t in enumerate(pi)}
            proj = {}; dist = {}
            q = deque()
            for t in pi: proj[t] = num[t]; dist[t] = 0; q.append(t)
            while q:
                u = q.popleft()
                for w in tadj[u]:
                    if w not in dist: dist[w] = dist[u] + 1; proj[w] = proj[u]; q.append(w)
            xs = range(A.a, A.b + 1)
            p = np.array([proj[phi[x]] for x in xs]); d = np.array([dist[phi[x]] for x in xs])
            off = A.a
            info = (A.idx, A.gen, (i0, j0))
            bump("P0", p[0] == 0 and p[-1] == lp, info + ("p(a)=%d p(b)=%d |pi|=%d" % (p[0], p[-1], lp),))
            dp = np.diff(p); dd = np.diff(d)
            bad = np.where((np.abs(dp) > 1) | ((dp != 0) & ((d[:-1] != 0) | (d[1:] != 0))) | (np.abs(dd) > 1))[0]
            stats["P1"][0] += len(dp)
            if len(bad):
                stats["P1"][1] += len(bad); viols.append(("P1", P.name) + info + ("x=%d" % (bad[0] + off),))
            incs = []
            for B in subs:
                inc = abs(int(p[B.b - off] - p[B.a - off])); incs.append(inc)
                ne = len(pie & edges_set(paths[B.idx]))
                bump("P2", inc == ne, info + ("sub %d: |dp|=%d edges=%d" % (B.idx, inc, ne),))
            # tiles
            tile_id = np.full(len(d), -1); tiles = []
            k = 0
            while k < len(d):
                if d[k] > 0:
                    e = k
                    while e + 1 < len(d) and d[e + 1] > 0: e += 1
                    tiles.append((k, e)); tile_id[k:e + 1] = len(tiles) - 1; k = e + 1
                else: k += 1
            for (u, e) in tiles:
                ok = (len(set(p[u:e + 1].tolist())) == 1 and d[u:e + 1].max() <= e - u + 1
                      and not (u == 0 and e == len(d) - 1))
                bump("P3", ok, info + ("tile [%d,%d]" % (u + off, e + off),))
            # gap steps
            gapstep = np.zeros(len(dp), bool)
            for B1, B2 in zip(subs, subs[1:]): gapstep[B1.b - off:B2.a - off] = True
            chg = dp != 0
            eta = max(incs) / s
            # step 5
            W_all = int(np.sum(gapstep & chg))
            tight("S5", lp, 2 * s + W_all + sum(incs))
            bump("S5", lp <= 2 * s + W_all + sum(incs), info + ("|pi|=%d 2s+W+sum=%d" % (lp, 2 * s + W_all + sum(incs)),))
            for j in range(0, M + 1):
                for mm in range(1, N // 2 ** j + 1):
                    Bf = subs[(mm - 1) * 2 ** j]; Bl = subs[mm * 2 ** j - 1]
                    lo, hi = Bf.a - off, Bl.b - off
                    nI = hi - lo + 1
                    cj = 2 ** j * s * (1 + j / (2 * M))
                    bump("cj", abs((nI - 1) - cj) < 1e-9, info + ("cluster j=%d m=%d len=%d c_j=%g" % (j, mm, nI - 1, cj),))
                    pI = p[lo:hi + 1]; dI = d[lo:hi + 1]
                    R = int(pI.max() - pI.min())
                    # step 1, all lambda 1..nI
                    hist = np.cumsum(np.bincount(np.minimum(dI, nI), minlength=nI + 1))
                    lam = np.arange(1, nI + 1)
                    lhs = hist[1:nI + 1]; rhs = K * (R + 2 * lam)
                    stats["S1"][0] += nI
                    tight("S1", float(np.max(lhs / rhs)), 1)
                    bl = np.where(lhs > rhs + 1e-9)[0]
                    if len(bl):
                        stats["S1"][1] += len(bl)
                        viols.append(("S1", P.name) + info + ("j=%d m=%d lam=%d count=%d K(R+2lam)=%.2f R=%d" % (j, mm, lam[bl[0]], lhs[bl[0]], rhs[bl[0]], R),))
                    # step 2
                    W = int(np.sum(gapstep[lo:hi] & chg[lo:hi]))
                    tight("S2", R, W + eta * s * 2 ** j + 2 * s)
                    bump("S2", R <= W + eta * s * 2 ** j + 2 * s + 1e-9, info + ("j=%d m=%d R=%d W=%d eta*s=%g" % (j, mm, R, W, eta * s),))
                    # step 3 'good' implication (where lambda_j >= 1)
                    lj = int(cj // (16 * K))
                    if lj >= 1 and R <= nI / (8 * K):
                        bump("S3good", int(np.sum(dI <= lj)) <= nI / 4, info + ("j=%d m=%d" % (j, mm),))
                    # (ii) cluster inside one tile -> no p-changing gap step
                    tids = set(tile_id[lo:hi + 1].tolist())
                    if len(tids) == 1 and -1 not in tids:
                        bump("ii", W == 0, info + ("j=%d m=%d W=%d" % (j, mm, W),))
                    # (ii) p-changing gap steps never inside a tile
                    gs = np.where(gapstep[lo:hi] & chg[lo:hi])[0] + lo
                    stats["ii"][0] += len(gs)
                    for x in gs:
                        if d[x] != 0 or d[x + 1] != 0:
                            stats["ii"][1] += 1; viols.append(("ii", P.name) + info + ("x=%d" % (x + off),)); break
                    # (i) d > lam -> tile with > lam vertices: test with lam = d(x)-1 for x in I
                    for x in range(lo, hi + 1):
                        if d[x] > 0:
                            u, e = tiles[tile_id[x]]
                            stats["i"][0] += 1
                            if not (e - u + 1 > d[x] - 1 and e - u + 1 >= d[x]):
                                stats["i"][1] += 1; viols.append(("i", P.name) + info + ("x=%d" % (x + off),))
        # section 6 chain on clusters of A (independent of pi)
        ellB = [len(paths[B.idx]) - 1 for B in subs]
        for st in range(N):
            src = phi[subs[st].a]
            D = bfs(tadj, src)
            for j in range(0, M + 1):
                if st % 2 ** j: continue
                Bf, Bl = subs[st], subs[st + 2 ** j - 1]
                gaps = sum(subs[i + 1].a - subs[i].b for i in range(st, st + 2 ** j - 1))
                bound = sum(ellB[st:st + 2 ** j]) + gaps + s
                Dx = [D[phi[x]] for x in range(Bf.a, Bl.b + 1)]
                tight("S6chain", max(Dx), bound)
                bump("S6chain", max(Dx) <= bound, (A.idx, A.gen, "cluster st=%d j=%d maxD=%d bound=%d" % (st, j, max(Dx), bound)))
                rho = max(1, max(Dx)); nX = Bl.b - Bf.a + 1
                tight("S6ball", nX, K * rho)
                bump("S6ball", nX <= K * rho + 1e-9, (A.idx, A.gen, "cluster st=%d j=%d |X|=%d K*rho=%.1f" % (st, j, nX, K * rho)))

TIGHT = {}
def tight(k, lhs, rhs):
    if rhs > 0: TIGHT[k] = max(TIGHT.get(k, 0), lhs / rhs)

KEYS = ["T3", "P0", "P1", "P2", "P3", "S1", "S2", "S5", "cj", "S3good", "i", "ii", "S6chain", "S6ball"]

def main():
    n, M, c = map(int, sys.argv[1:4]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    rng = random.Random(seed)
    G = build(n, M, c)
    print("instance n=%d M=%d c=%d: S=%d |V|=%d atoms=%d s=%s" % (n, M, c, G["S"], G["V"], len(G["atoms"]), G["s"]))
    gc = graph_checks(G, full_growth=G["V"] <= 6000, rng=rng)
    print("G1 tested=%d viol=%d" % gc["G1"])
    print("G2 tested=%d viol=%d worst sum/|W|=%.4f" % gc["G2"])
    print("G3 tested=%d viol=%d max=%d at (r,lo,hi)=%s" % gc["G3"])
    print("Lemma1 max |B(v,r)|/r = %s" % (gc["L1"],))
    sys.stdout.flush()
    Ps = build_partitions(G, rng)
    stats = {k: [0, 0] for k in KEYS}; viols = []
    for P in Ps:
        err = verify_tp(G, P)
        if err:
            print("PARTITION %s INVALID: %s" % (P.name, err)); continue
        bags = defaultdict(int)
        for t in P.phi: bags[t] += 1
        g = max(bags.values())
        h = tree_h(P.tadj)[0]
        K = g * h
        print("TP %-34s nodes=%6d g=%4d h=%7.3f K=%9.2f" % (P.name, len(P.tadj), g, h, K)); sys.stdout.flush()
        section4(G, P, K, g, rng, stats, viols)
    for k in KEYS: print("CHECK %-8s tested=%9d violations=%d" % (k, stats[k][0], stats[k][1]))
    for v in viols: print("VIOLATION", v)
    print("TIGHT", {k: round(v, 4) for k, v in TIGHT.items()})

if __name__ == "__main__":
    main()
