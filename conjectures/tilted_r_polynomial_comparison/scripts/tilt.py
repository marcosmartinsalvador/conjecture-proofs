# Compare the two definitions of tilted R-polynomials in type A (permutations of 1..n).
#  (GGG)  the recurrences of Gao-Gao-Gao, arXiv:2602.05326v2, Proposition 6.19 (label prop:r-poly-2)
#  (HY)   the path formula of He-Yu, arXiv:2610.14991v1, Theorem 4.8 (label thm:R-poly): increasing paths of
#         minimal weight in the tilted Bruhat graph, here for the lexicographic reflection order
# usage: python3 tilt.py n [number_of_random_start_points_u]
#   all pairs (u,v) when the second argument is absent; for n <= 4 every sequence a with u <~_a v is used,
#   for n >= 5 two of them. Prints the number of pairs on which the two definitions differ.
import sys, itertools
from functools import lru_cache
from collections import deque
n = int(sys.argv[1])
perms = list(itertools.permutations(range(1, n + 1)))
def mul_t(w, i, j):            # w * t_ij  (swap positions i<j, 0-based)
    w = list(w); w[i], w[j] = w[j], w[i]; return tuple(w)
# ---------- polynomials in q as tuples of ints (coefficient lists) ----------
def padd(a, b):
    m = max(len(a), len(b)); r = [0] * m
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += x
    while r and r[-1] == 0: r.pop()
    return tuple(r)
def pmul(a, b):
    if not a or not b: return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    while r and r[-1] == 0: r.pop()
    return tuple(r)
Q = (0, 1); QM1 = (-1, 1); ONE = (1,)
# ---------- GGG side ----------
def key(r):                     # shifted linear order <=_r : r < r+1 < ... < n < 1 < ... < r-1
    return lambda x: (x - r) % n
def gale_le(A, B, r):
    k = key(r); a = sorted(A, key=k); b = sorted(B, key=k)
    return all(k(x) <= k(y) for x, y in zip(a, b))
@lru_cache(maxsize=None)
def lesssim(u, v, a):           # Corollary "alter-a-lesssim"
    for k in range(1, n):
        if not gale_le(u[:k], v[:k], a[k - 1]): return False
        if not gale_le(u[:k], v[:k], a[k]): return False
    return True
def des(w, a):                  # a-descents (1-based i)
    return [i for i in range(1, n) if a[i - 1] == a[i] and key(a[i - 1])(w[i - 1]) > key(a[i - 1])(w[i])]
def flatten(a):
    ext = list(a) + [1]
    jumps = [j for j in range(1, n + 1) if ext[j - 1] != ext[j]]
    if not jumps: return None
    jm = jumps[0]
    return tuple([ext[jm]] * jm + list(a[jm:]))
@lru_cache(maxsize=None)
def Rggg(u, v, a):
    if u == v: return ONE
    if not lesssim(u, v, a): return ()
    D = des(v, a)
    if D:
        i = D[0]
        us, vs = mul_t(u, i - 1, i), mul_t(v, i - 1, i)
        if i in des(u, a): return Rggg(us, vs, a)
        return padd(pmul(Q, Rggg(us, vs, a)), pmul(QM1, Rggg(u, vs, a)))
    f = flatten(a)
    assert f is not None, (u, v, a)
    return Rggg(u, v, f)
# ---------- quantum Bruhat graph: distance and weight ----------
def qbg_edges(w):
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            mid = w[i + 1:j]
            if w[i] < w[j] and not any(w[i] < x < w[j] for x in mid):
                out.append((mul_t(w, i, j), None))
            elif w[i] > w[j] and all(w[j] < x < w[i] for x in mid):
                out.append((mul_t(w, i, j), (i, j)))
    return out
def qbg_from(u):
    zero = tuple([0] * (n - 1))
    dist = {u: 0}; wt = {u: zero}; dq = deque([u])
    while dq:
        w = dq.popleft()
        for x, qe in qbg_edges(w):
            if x not in dist:
                dist[x] = dist[w] + 1
                d = list(wt[w])
                if qe:
                    for k in range(qe[0], qe[1]): d[k] += 1
                wt[x] = tuple(d); dq.append(x)
    return dist, wt
# ---------- HY side: increasing minimal-weight paths in TBG ----------
def hy_all(u, order, dist, wt):
    """returns dict v -> polynomial in q given by the path formula; order = list of (i,j) labels"""
    cap = tuple(max(wt[v][k] for v in perms) for k in range(n - 1))
    states = {(u, tuple([0] * (n - 1))): {0: 1}}      # (perm, weight) -> {length: count}
    for (i, j) in order:
        new = {}
        for (w, d), cnt in states.items():
            x = mul_t(w, i, j)
            if w[i] < w[j]: d2 = d
            else:
                d2 = list(d)
                for k in range(i, j): d2[k] += 1
                d2 = tuple(d2)
                if any(d2[k] > cap[k] for k in range(n - 1)): continue
            tgt = new.setdefault((x, d2), {})
            for L, c in cnt.items(): tgt[L + 1] = tgt.get(L + 1, 0) + c
        for k_, cnt in new.items():
            tgt = states.setdefault(k_, {})
            for L, c in cnt.items(): tgt[L] = tgt.get(L, 0) + c
    res = {}
    for v in perms:
        cnt = states.get((v, wt[v]), {})
        l = dist[v]; p = ()
        for L, c in cnt.items():
            # q^{l/2} (q^{1/2}-q^{-1/2})^L = q^{(l-L)/2} (q-1)^L
            assert (l - L) % 2 == 0 and l >= L, (u, v, l, L)
            t = (c,)
            for _ in range(L): t = pmul(t, QM1)
            for _ in range((l - L) // 2): t = pmul(t, Q)
            p = padd(p, t)
        res[v] = p
    return res
def find_a(u, v, pick):
    """a sequence a with u <~_a v: a_1 in V_1, a_k in V_{k-1} & V_k, a_n in V_{n-1}, where V_k = {r : u[k] <=_r v[k]}
       (Corollary alter-a-lesssim); pick = min or max chooses among the admissible values"""
    V = [None] + [set(r for r in range(1, n + 1) if gale_le(u[:k], v[:k], r)) for k in range(1, n)]
    a = [pick(V[1])] + [pick(V[k - 1] & V[k]) for k in range(2, n)] + [pick(V[n - 1])]
    return tuple(a)
if __name__ == "__main__":
    import random
    lex = [(i, j) for i in range(n) for j in range(i + 1, n)]
    sample = int(sys.argv[2]) if len(sys.argv) > 2 else None
    random.seed(2026)
    starts = perms if sample is None else random.sample(perms, sample)
    allseq = list(itertools.product(range(1, n + 1), repeat=n)) if n <= 4 else None
    bad = 0; tot = 0; adep = 0
    for u in starts:
        dist, wt = qbg_from(u)
        H = hy_all(u, lex, dist, wt)
        for v in perms:
            if allseq is not None: good = [a for a in allseq if lesssim(u, v, a)]     # every a, for n <= 4
            else: good = sorted({find_a(u, v, min), find_a(u, v, max)})                # two choices of a, for n >= 5
            assert good and all(lesssim(u, v, a) for a in good)
            vals = {Rggg(u, v, a) for a in good}
            if len(vals) > 1: adep += 1
            tot += 1
            if H[v] not in vals or len(vals) > 1:
                bad += 1
                if bad <= 8: print('MISMATCH u=%s v=%s l=%d wt=%s  GGG=%s  HY=%s  a=%s' % (u, v, dist[v], wt[v], sorted(vals), H[v], good[0]))
        if n >= 6: Rggg.cache_clear(); lesssim.cache_clear()
    print('n=%d start points u=%d pairs=%d mismatches=%d a_dependent=%d' % (n, len(starts), tot, bad, adep))
