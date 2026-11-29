"""Shared code of the independent tests.

Written from the definitions in the two papers (GGG = arXiv:2602.05326v2, HY =
arXiv:2610.14991v1) without reading the programs in the folder above. Python 3, standard
library only.

Conventions: a permutation w of [n] is a tuple (w_1, ..., w_n) of values 1..n.
Positions are 0-indexed inside the code; t_ij swaps the entries in two positions
(right multiplication). A coweight is a tuple of n-1 integers, the coordinates in
the simple coroots. The coroot of e_i - e_j (positions i < j, 1-indexed) has ones in
coordinates i, ..., j-1.
"""
import itertools
from collections import deque


def perms(n):
    return list(itertools.permutations(range(1, n + 1)))


def inv(w):
    n = len(w)
    return sum(1 for i in range(n) for j in range(i + 1, n) if w[i] > w[j])


def swap(w, i, j):
    l = list(w)
    l[i], l[j] = l[j], l[i]
    return tuple(l)


def coroot(n, i, j):
    """coroot of e_{i+1} - e_{j+1} for 0-indexed positions i < j"""
    return tuple(1 if i <= k < j else 0 for k in range(n - 1))


def vadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def vsub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def vge(a, b):
    return all(x >= y for x, y in zip(a, b))


def zero(n):
    return (0,) * (n - 1)


# ---------------------------------------------------------------- quantum Bruhat graph
def qbg_edges(w):
    """Edges of the quantum Bruhat graph out of w (GGG 2.3.5, HY 1.3):
    w -> w t_ij of weight 0 if l(w t_ij) = l(w)+1, of weight coroot if
    l(w t_ij) = l(w) + 1 - 2(j-i)."""
    n = len(w)
    lw = inv(w)
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            x = swap(w, i, j)
            d = inv(x) - lw
            if d == 1:
                out.append((x, zero(n), (i, j)))
            elif d == 1 - 2 * (j - i):
                out.append((x, coroot(n, i, j), (i, j)))
    return out


class QBG:
    """All-pairs shortest path lengths l(u,v) and the weight wt(u,v) of one shortest
    path (the one found by breadth-first search). That all shortest paths have the
    same weight is GGG Lemma 2.16; rv_cited.py tests it."""

    def __init__(self, n):
        self.n = n
        self.P = perms(n)
        self.idx = {w: k for k, w in enumerate(self.P)}
        self.E = {w: qbg_edges(w) for w in self.P}
        self._d = {}
        self._w = {}

    def bfs(self, u):
        if u in self._d:
            return self._d[u], self._w[u]
        dist = {u: 0}
        wt = {u: zero(self.n)}
        dq = deque([u])
        while dq:
            x = dq.popleft()
            for (y, c, _) in self.E[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    wt[y] = vadd(wt[x], c)
                    dq.append(y)
        self._d[u] = dist
        self._w[u] = wt
        return dist, wt

    def l(self, u, v):
        return self.bfs(u)[0][v]

    def wt(self, u, v):
        return self.bfs(u)[1][v]

    def interval(self, u, v):
        L = self.l(u, v)
        du = self.bfs(u)[0]
        return [w for w in self.P if du[w] + self.l(w, v) == L]

    def prec_eq(self, u, v, x, y):
        """x <= y in the poset [u,v] (GGG Definition 2.20)"""
        return self.l(u, x) + self.l(x, y) + self.l(y, v) == self.l(u, v)


# ---------------------------------------------------------------- GGG's orders
def key_r(x, r, n):
    """position of x in the order r < r+1 < ... < n < 1 < ... < r-1"""
    return (x - r) % n


def gale_le(A, B, r, n):
    """A <=_r B in the shifted Gale order (GGG Definition 3.7), from the definition"""
    a = sorted(key_r(x, r, n) for x in A)
    b = sorted(key_r(x, r, n) for x in B)
    return all(x <= y for x, y in zip(a, b))


def cyc(a, b, n):
    """cyclic interval [a, b)_c (GGG Definition 2.14)"""
    if a <= b:
        return set(range(a, b))
    return set(range(a, n + 1)) | set(range(1, b))


def le_a(u, v, a):
    n = len(u)
    return all(gale_le(u[:k], v[:k], a[k - 1], n) for k in range(1, n + 1))


def sim_a(u, v, a):
    """u ~_a v (GGG Definition 3.8); for k = n the condition is empty"""
    n = len(u)
    for k in range(1, n):
        I = cyc(a[k - 1], a[k], n)
        if len(I & set(u[:k])) != len(I & set(v[:k])):
            return False
    return True


def lesssim_def(u, v, a):
    """u <~_a v, from Definition 3.8"""
    return le_a(u, v, a) and sim_a(u, v, a)


def lesssim(u, v, a):
    """u <~_a v, in the form of GGG Corollary 3.11"""
    n = len(u)
    for k in range(1, n):
        if not gale_le(u[:k], v[:k], a[k - 1], n):
            return False
        if a[k] != a[k - 1] and not gale_le(u[:k], v[:k], a[k], n):
            return False
    return True


def l_a(w, a):
    n = len(w)
    return sum(1 for i in range(n) for j in range(i + 1, n)
               if key_r(w[i], a[i], n) > key_r(w[j], a[i], n))


def des_a(w, a):
    """Des_a(w), as a list of 0-indexed positions i (meaning s_{i+1})"""
    n = len(w)
    return [i for i in range(n - 1)
            if a[i] == a[i + 1] and key_r(w[i], a[i], n) > key_r(w[i + 1], a[i], n)]


def asc_a(w, a):
    n = len(w)
    return [i for i in range(n - 1)
            if a[i] == a[i + 1] and key_r(w[i], a[i], n) < key_r(w[i + 1], a[i], n)]


def jumps(a):
    n = len(a)
    ext = list(a) + [1]
    return [j for j in range(1, n + 1) if ext[j - 1] != ext[j]]


def flatten(a):
    n = len(a)
    J = jumps(a)
    assert J, "flatten is not defined for a = (1,...,1)"
    jm = J[0]
    ext = list(a) + [1]
    val = ext[jm]
    return tuple(val if j <= jm else a[j - 1] for j in range(1, n + 1))


def depth(A, B, n):
    h = 0
    m = 0
    A = set(A)
    B = set(B)
    for i in range(1, n + 1):
        if i in A and i not in B:
            h += 1
        elif i in B and i not in A:
            h -= 1
        m = min(m, h)
    return -m


def depth_weight(u, v):
    n = len(u)
    return tuple(depth(u[:k], v[:k], n) for k in range(1, n))


def some_a(u, v, pick=min):
    """A sequence a with u <~_a v, built as in the proof of GGG Theorem 3.12: a_{k+1}
    is a common lowest point of the lattice paths for k and k+1. pick chooses among
    the candidates."""
    n = len(u)

    def lows(k):
        if k == 0 or k == n:
            return set(range(1, n + 1))
        return {r for r in range(1, n + 1) if gale_le(u[:k], v[:k], r, n)}

    a = []
    for k in range(1, n + 1):
        c = lows(k - 1) & lows(k)
        assert c
        a.append(pick(c))
    a = tuple(a)
    assert lesssim(u, v, a)
    return a


# ---------------------------------------------------------------- polynomials
def padd(p, q):
    m = max(len(p), len(q))
    r = [0] * m
    for i, c in enumerate(p):
        r[i] += c
    for i, c in enumerate(q):
        r[i] += c
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


def pmul(p, q):
    if not p or not q:
        return ()
    r = [0] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        if c:
            for j, d in enumerate(q):
                r[i + j] += c * d
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


def pshift(p, k=1):
    return (0,) * k + tuple(p) if p else ()


def ppow(p, k):
    r = (1,)
    for _ in range(k):
        r = pmul(r, p)
    return r


def z_to_q(pz, L):
    """q^{L/2} * sum_m c_m (q^{1/2} - q^{-1/2})^m as a polynomial in q;
    needs L - m even and >= 0 whenever c_m != 0"""
    r = ()
    for m, c in enumerate(pz):
        if c == 0:
            continue
        assert (L - m) % 2 == 0 and L - m >= 0, (pz, L)
        r = padd(r, pmul((c,), pshift(ppow((-1, 1), m), (L - m) // 2)))
    return r


# ---------------------------------------------------------------- GGG's recurrences
class Rec:
    """The family R_{u,v,a} of GGG Proposition 6.19, computed literally. In rule (3)
    every i in Des_a(v) is tried and the answers must agree."""

    def __init__(self, check_all_i=True):
        self.memo = {}
        self.check_all_i = check_all_i
        self.disagreements = 0

    def R(self, u, v, a):
        key = (u, v, a)
        if key in self.memo:
            return self.memo[key]
        if u == v:
            res = (1,)
        elif not lesssim(u, v, a):
            res = ()
        else:
            D = des_a(v, a)
            if D:
                Du = set(des_a(u, a))
                vals = []
                for i in (D if self.check_all_i else D[:1]):
                    us = swap(u, i, i + 1)
                    vs = swap(v, i, i + 1)
                    if i in Du:
                        val = self.R(us, vs, a)
                    else:
                        val = padd(pshift(self.R(us, vs, a)),
                                   pmul((-1, 1), self.R(u, vs, a)))
                    vals.append(val)
                if any(x != vals[0] for x in vals):
                    self.disagreements += 1
                res = vals[0]
            else:
                res = self.R(u, v, flatten(a))
        self.memo[key] = res
        return res


# ---------------------------------------------------------------- reflection orderings
def is_reflection_ordering(order, n):
    """GGG Section 2: e_i - e_k lies between e_i - e_j and e_j - e_k for i<j<k.
    order is a list of 0-indexed position pairs (i,j), i<j."""
    pos = {t: k for k, t in enumerate(order)}
    if len(pos) != n * (n - 1) // 2:
        return False
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                x, y, z = pos[(i, j)], pos[(i, k)], pos[(j, k)]
                if not (x < y < z or z < y < x):
                    return False
    return True


def all_reflection_orderings(n):
    """by brute force over all total orders; only for n <= 4"""
    roots = [(i, j) for i in range(n) for j in range(i + 1, n)]
    return [list(o) for o in itertools.permutations(roots) if is_reflection_ordering(o, n)]


def ordering_from_word(word, n):
    """Bjorner's map (GGG Lemma 2.3): gamma_j = s_{i_1}...s_{i_{j-1}}(alpha_{i_j}).
    word is a list of 0-indexed simple reflections. The root s_{i_1}..s_{i_{j-1}}(alpha)
    is e_a - e_b where (a, b) are the values moved; computed with permutations acting
    on indices."""
    w = list(range(n))  # w = s_{i_1} ... s_{i_{j-1}} as a map on indices
    out = []
    for i in word:
        a, b = w[i], w[i + 1]
        out.append((min(a, b), max(a, b)))
        # w := w * s_i
        w[i], w[i + 1] = w[i + 1], w[i]
    return out


def random_reduced_word_w0(n, rng):
    """a random reduced word of w_0: sort the identity upwards by random ascents"""
    w = list(range(n))
    word = []
    N = n * (n - 1) // 2
    while len(word) < N:
        asc = [i for i in range(n - 1) if w[i] < w[i + 1]]
        i = rng.choice(asc)
        w[i], w[i + 1] = w[i + 1], w[i]
        word.append(i)
    return word


def random_reflection_ordering(n, rng):
    o = ordering_from_word(random_reduced_word_w0(n, rng), n)
    assert is_reflection_ordering(o, n)
    return o


def lex_ordering(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


# ---------------------------------------------------------------- the two graphs
def tbg_weight(w, i, j):
    """weight of the edge w -> w t_ij of HY's tilted Bruhat graph (Definition 4.4)"""
    n = len(w)
    return zero(n) if w[i] < w[j] else coroot(n, i, j)


def interval_graph_pathsum(G, u, v, order):
    """Sum of z^{length} over the directed paths from u to v in the tilted Bruhat
    interval graph of [u,v] (GGG, statement of Conjecture 6.23) whose labels strictly
    increase for the given ordering. Returned as a polynomial in z."""
    I = set(G.interval(u, v))
    f = {u: (1,)}
    for (i, j) in order:
        add = {}
        for w, p in f.items():
            x = swap(w, i, j)
            if x in I and G.prec_eq(u, v, w, x):  # w < x in the poset (w != x)
                add[x] = pshift(p)
        for x, p in add.items():
            f[x] = padd(f.get(x, ()), p)
    return f.get(v, ())


def tbg_pathsums(n, u, order, maxlen=None):
    """All label-increasing paths from u in the tilted Bruhat graph, grouped by end
    point and weight: dict (v, weight) -> polynomial in z."""
    f = {(u, zero(n)): (1,)}
    for (i, j) in order:
        add = {}
        for (w, lam), p in f.items():
            x = swap(w, i, j)
            key = (x, vadd(lam, tbg_weight(w, i, j)))
            add[key] = padd(add.get(key, ()), pshift(p))
        for key, p in add.items():
            f[key] = padd(f.get(key, ()), p)
    return f
