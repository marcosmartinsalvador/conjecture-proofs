# Second review, test T2: Theorem B and He-Yu's Theorem 4.8 straight from He and Yu's
# definition, going round the proof.
#
#   left side : He and Yu's tilted R-polynomial (arXiv:2610.14991v1, Definition 4.1): the
#               Kazhdan-Lusztig R-polynomial of the affine Weyl group for the pair
#               w(u), w(v), where w(z) = z t^{-(mu + wt(x,z))} x^{-1}, x = u, and mu is
#               "sufficiently dominant regular" (<mu,alpha> >= 3 l(w0) + 3). Computed with
#               the defining recurrence of R-polynomials and He-Yu's length formula (their
#               equation (2.1), label eq:len; simple reflections s_1..s_{n-1} and
#               s_0 = t^{-theta^vee} s_theta).
#   right side: the path sum of Gao-Gao-Gao's Conjecture 6.23 over the tilted Bruhat
#               interval graph, as a polynomial in q.
#
# By Theorem A the right side is Gao-Gao-Gao's polynomial, so equality is Theorem B.
# Calibration: the one pair He and Yu computed themselves (their Example 4.16, n = 6).
# Nothing here is shared with the programs in ../ or ../independent/. Standard library only.
# usage: python3 rv2_affine.py n [number_of_random_pairs]     (all pairs if absent)
#        python3 rv2_affine.py example
import sys, itertools, random
from collections import deque
from functools import lru_cache
sys.setrecursionlimit(100000)

def setup(n_):
    global n, perms, roots
    n = n_
    roots = [(i, j) for i in range(n) for j in range(i + 1, n)]

# ---------- polynomials in q: tuples of coefficients ----------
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

# ---------- finite side: quantum Bruhat graph with weights ----------
def swap(w, i, j):
    w = list(w); w[i], w[j] = w[j], w[i]; return tuple(w)
def inv(w): return sum(1 for i in range(n) for j in range(i + 1, n) if w[i] > w[j])
def bfs(x):
    """distance and weight (in simple coroots) of shortest paths from x in the quantum Bruhat graph"""
    d = {x: 0}; wt = {x: (0,) * (n - 1)}; dq = deque([x])
    while dq:
        w = dq.popleft(); lw = inv(w)
        for (i, j) in roots:
            y = swap(w, i, j); ly = inv(y)
            if ly == lw + 1: e = wt[w]
            elif ly == lw + 1 - 2 * (j - i):
                e = tuple(c + (1 if i <= k < j else 0) for k, c in enumerate(wt[w]))
            else: continue
            if y not in d: d[y] = d[w] + 1; wt[y] = e; dq.append(y)
    return d, wt
_bfs = {}
def B(x):
    if x not in _bfs: _bfs[x] = bfs(x)
    return _bfs[x]

def path_poly(u, v, order):
    """Conjecture 6.23: sum over increasing paths P of the interval graph of q^{(l-l(P))/2}(q-1)^{l(P)}"""
    du = B(u)[0]; L = du[v]
    inside = [w for w in du if du[w] + B(w)[0][v] == L]
    ins = set(inside)
    def prec(a, b): return a != b and du[a] + B(a)[0][b] + B(b)[0][v] == L
    state = {u: {0: 1}}
    for (i, j) in order:
        add = {}
        for w, cnt in state.items():
            y = swap(w, i, j)
            if y in ins and prec(w, y):
                t = add.setdefault(y, {})
                for m, c in cnt.items(): t[m + 1] = t.get(m + 1, 0) + c
        for y, cnt in add.items():
            t = state.setdefault(y, {})
            for m, c in cnt.items(): t[m] = t.get(m, 0) + c
    res = ()
    for m, c in state.get(v, {}).items():
        assert (L - m) % 2 == 0 and L >= m
        t = (c,)
        for _ in range(m): t = pmul(t, (-1, 1))
        t = pmul(t, (0,) * ((L - m) // 2) + (1,))
        res = padd(res, t)
    return res

# ---------- affine side: elements t^lam z as (lam, z), lam in Z^n, z a permutation ----------
def act(z, lam):                    # z(lam): the coordinate i of lam moves to z_i
    out = [0] * n
    for i in range(n): out[z[i] - 1] = lam[i]
    return tuple(out)
def pmulperm(z, y): return tuple(z[y[i] - 1] for i in range(n))
def pinv(z):
    out = [0] * n
    for i in range(n): out[z[i] - 1] = i + 1
    return tuple(out)
def amul(g, h):                     # (t^a z)(t^b y) = t^{a + z(b)} zy
    (a, z), (b, y) = g, h
    zb = act(z, b)
    return (tuple(a[i] + zb[i] for i in range(n)), pmulperm(z, y))
def alen(g):                        # He-Yu (2.1)
    lam, z = g; zi = pinv(z); tot = 0
    for (i, j) in roots:            # alpha = e_i - e_j, i < j (0-based)
        pair = lam[i] - lam[j]
        if zi[i] < zi[j]: tot += abs(pair)          # z^{-1}(alpha) positive
        else: tot += abs(pair + 1)
    return tot
def gens():
    ident = tuple(range(1, n + 1)); zero = (0,) * n
    G = [(zero, swap(ident, k, k + 1)) for k in range(n - 1)]
    th = [0] * n; th[0] = -1; th[n - 1] = 1          # -theta^vee
    G.append((tuple(th), swap(ident, 0, n - 1)))     # s_0 = t^{-theta^vee} s_theta
    return G
@lru_cache(maxsize=None)
def Raff(x, y):
    lx, ly = alen(x), alen(y)
    if x == y: return (1,)
    if ly <= lx: return ()
    for s in GENS:
        ys = amul(y, s)
        if alen(ys) < ly:
            xs = amul(x, s)
            if alen(xs) < lx: return Raff(xs, ys)
            return padd(pmul((0, 1), Raff(xs, ys)), pmul((-1, 1), Raff(x, ys)))
    raise AssertionError('no right descent')
def realize(z, x, M, sign=-1):
    """w_{mu,x}(z) = z t^{sign (mu + wt(x,z))} x^{-1},  mu = M * (n-1, n-3, ..., 1-n);  He-Yu: sign = -1"""
    d = B(x)[1][z]
    nu = [M * (n - 1 - 2 * i) for i in range(n)]
    for k in range(n - 1): nu[k] += d[k]; nu[k + 1] -= d[k]
    lam = act(z, tuple(sign * c for c in nu))
    return (lam, pmulperm(z, pinv(x)))

def run_pair(u, v, order, sign=-1):
    N = n * (n - 1) // 2
    M = (3 * N + 3 + 1) // 2 + 1                     # <mu, alpha_i> = 2M >= 3 l(w0) + 3
    r = Raff(realize(u, u, M, sign), realize(v, u, M, sign))
    return r, path_poly(u, v, order)

if sys.argv[1] == 'example':
    setup(6); GENS = gens()
    for g in GENS: assert alen(g) == 1 and amul(g, g) == ((0,) * n, tuple(range(1, n + 1)))
    u = (5, 1, 2, 3, 4, 6); v = (2, 4, 6, 5, 1, 3)
    for sign in (-1, 1):
        r, pth = run_pair(u, v, roots, sign)
        print('sign %+d: affine R-polynomial %s' % (sign, r))
    print('path sum (lexicographic ordering)  %s' % (pth,))
    print('He-Yu Example 4.16                 %s' % ((1, -6, 17, -30, 36, -30, 17, -6, 1),))
    print('l(u,v) =', B(u)[0][v], ' wt(u,v) =', B(u)[1][v])
else:
    setup(int(sys.argv[1])); GENS = gens()
    for g in GENS: assert alen(g) == 1 and amul(g, g) == ((0,) * n, tuple(range(1, n + 1)))
    perms = list(itertools.permutations(range(1, n + 1)))
    pairs = [(u, v) for u in perms for v in perms]
    if len(sys.argv) > 2:
        random.seed(11); pairs = random.sample(pairs, int(sys.argv[2]))
    rev = list(reversed(roots)); bad = 0
    for (u, v) in pairs:
        r, p1 = run_pair(u, v, roots)
        p2 = path_poly(u, v, rev)
        if not (r == p1 == p2):
            bad += 1
            if bad <= 5: print('MISMATCH', u, v, 'affine', r, 'paths', p1, p2)
        if n >= 5: Raff.cache_clear()
    print('n=%d pairs=%d mismatches between He-Yu affine R-polynomial and the path sum: %d' % (n, len(pairs), bad))
