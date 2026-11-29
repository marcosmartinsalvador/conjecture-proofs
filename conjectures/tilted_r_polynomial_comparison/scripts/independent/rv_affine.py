"""Independent test of Theorem B from He and Yu's own definition (HY Definition 4.1):
R^tilt_{u,v} is the Kazhdan-Lusztig R-polynomial, in the affine Weyl group of type A,
of the pair ( w(u), w(v) ), where w(z) = z t^{-(mu + wt(x,z))} x^{-1}, u <=_x v, and mu
is "sufficiently dominant regular": <mu, alpha> >= 3 l(w_0) + 3 for all positive roots.

The affine R-polynomial is computed by the defining recurrence (HY section 4.1), with
the length function of HY equation (2.1). It is compared with the path formula of
Conjecture 6.23 / Theorem A computed in rv_core.py. Nothing from HY Theorem 4.8 or
from PROOF.md is used.

Elements of the affine Weyl group are pairs (lam, z) = t^lam z, lam in Z^n with sum 0,
z a permutation; z acts on Z^n by z(e_i) = e_{z(i)}.

usage: python3 rv_affine.py n [K random pairs] [seed]
"""
import sys, random
from collections import deque
from rv_core import *

n = int(sys.argv[1])
K = int(sys.argv[2]) if len(sys.argv) > 2 else None
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 3)
G = QBG(n)
P = G.P
N = n * (n - 1) // 2
ID = tuple(range(1, n + 1))


def pinv(z):
    r = [0] * n
    for i, x in enumerate(z):
        r[x - 1] = i + 1
    return tuple(r)


def pmulp(z, y):
    """(z y)(i) = z(y(i))"""
    return tuple(z[y[i] - 1] for i in range(n))


def act(z, lam):
    """z(lam): coordinate lam_i moves to place z(i)"""
    r = [0] * n
    for i in range(n):
        r[z[i] - 1] = lam[i]
    return tuple(r)


def length(w):
    """HY (2.1): l(t^lam z) = sum over positive roots alpha of |<lam,alpha>| if
    z^{-1}(alpha) > 0 and |<lam,alpha> + 1| if z^{-1}(alpha) < 0"""
    lam, z = w
    zi = pinv(z)
    tot = 0
    for i in range(n):
        for j in range(i + 1, n):
            p = lam[i] - lam[j]
            if zi[i] > zi[j]:
                p += 1
            tot += abs(p)
    return tot


def mul_simple(w, i):
    """w * s_i for i = 1..n-1, and w * s_0 with s_0 = t^{-theta^vee} s_theta"""
    lam, z = w
    if i >= 1:
        return (lam, swap(z, i - 1, i))
    l2 = list(lam)
    l2[z[0] - 1] -= 1       # lam - z(theta^vee), theta^vee = e_1 - e_n
    l2[z[n - 1] - 1] += 1
    return (tuple(l2), swap(z, 0, n - 1))


E = ((0,) * n, ID)

# sanity: the formula is the Coxeter length for {s_0, ..., s_{n-1}} on a ball
dist = {E: 0}
dq = deque([E])
RAD = 9 if n <= 4 else 7
while dq:
    w = dq.popleft()
    if dist[w] == RAD:
        continue
    for i in range(n):
        x = mul_simple(w, i)
        if x not in dist:
            dist[x] = dist[w] + 1
            dq.append(x)
bad_len = sum(1 for w, d in dist.items() if length(w) != d)
print(f"length formula against word length on the ball of radius {RAD}: "
      f"{len(dist)} elements, {bad_len} failures")


def Rpoly(x, y, memo):
    """affine Kazhdan-Lusztig R-polynomial by the defining recurrence"""
    key = (x, y)
    if key in memo:
        return memo[key]
    lx, ly = length(x), length(y)
    if x == y:
        res = (1,)
    elif lx >= ly:
        res = ()
    else:
        for i in range(n):
            ys = mul_simple(y, i)
            if length(ys) < ly:
                break
        else:
            raise AssertionError("no descent")
        xs = mul_simple(x, i)
        if length(xs) < lx:
            res = Rpoly(xs, ys, memo)
        else:
            res = padd(pshift(Rpoly(xs, ys, memo)), pmul((-1, 1), Rpoly(x, ys, memo)))
    memo[key] = res
    return res


def cochar(c):
    """coordinates in simple coroots -> vector in Z^n"""
    r = [0] * n
    for k, ck in enumerate(c):
        r[k] += ck
        r[k + 1] -= ck
    return tuple(r)


def realize(z, x, mu):
    """w_{mu,x}(z) = z t^{-(mu + wt(x,z))} x^{-1} = t^{-z(mu + wt(x,z))} (z x^{-1})"""
    nu = tuple(a + b for a, b in zip(mu, cochar(G.wt(x, z))))
    return (tuple(-c for c in act(z, nu)), pmulp(z, pinv(x)))


bound = 3 * N + 3
step = bound + (bound % 2 if n % 2 == 0 else 0)  # (n-1)*step must be even
if ((n - 1) * step) % 2:
    step += 1
mu = tuple(((n - 1 - 2 * i) * step) // 2 for i in range(n))
assert sum(mu) == 0 and all(mu[i] - mu[i + 1] >= bound for i in range(n - 1))
print(f"n={n}: mu = {mu}, required <mu,alpha> >= {bound}")

sys.setrecursionlimit(100000)
if K is None:
    pairs = [(u, v) for u in P for v in P]
else:
    pairs = [(rng.choice(P), rng.choice(P)) for _ in range(K)]
lex = lex_ordering(n)
mism = lendiff = xdep = 0
nx = 0
for (u, v) in pairs:
    L = G.l(u, v)
    want = z_to_q(interval_graph_pathsum(G, u, v, lex), L)
    # every x with u <=_x v when n <= 4, otherwise x = u and one more if there is one
    xs_ok = [x for x in P if vadd(G.wt(x, u), G.wt(u, v)) == G.wt(x, v)]
    assert u in xs_ok
    if n > 4:
        others = [x for x in xs_ok if x != u]
        xs_ok = [u] + ([rng.choice(others)] if others else [])
    vals = set()
    for x in xs_ok:
        nx += 1
        wu, wv = realize(u, x, mu), realize(v, x, mu)
        if length(wv) - length(wu) != L:
            lendiff += 1
        vals.add(Rpoly(wu, wv, {}))
    if len(vals) != 1:
        xdep += 1
    if vals != {want}:
        mism += 1
print(f"n={n} pairs={len(pairs)} (u,v,x) triples={nx}: affine R-polynomial != path formula: {mism}; "
      f"depends on x: {xdep}; l(w(v)) - l(w(u)) != l(u,v): {lendiff}")

if n == 6:
    u = (5, 1, 2, 3, 4, 6)
    v = (2, 4, 6, 5, 1, 3)
    mu6 = (120, 72, 24, -24, -72, -120)
    r = Rpoly(realize(u, u, mu6), realize(v, u, mu6), {})
    print("HY Example 4.16 with their mu and x = u:", r)
