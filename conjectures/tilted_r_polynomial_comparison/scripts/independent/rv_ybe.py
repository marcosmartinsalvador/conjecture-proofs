"""Independent test of Lemma 3, Claim 1 of PROOF.md: the reading of the Yang-Baxter
product of Brenti, Fomin and Postnikov (arXiv:math/9805079, Theorem 3.1 with
Proposition 2.5) as a count of marked paths.

Part 1 (the cited theorem, literally). Operators on the group algebra, acting by LEFT
multiplication as in BFP (3.1)-(3.2):  R_tau(w) = w + eps * c * (tau w), with
c = p_tau = E1/(E1-E2) if l(tau w) > l(w) and c = q_tau = E2/(E1-E2) otherwise,
E1 = 1, E2(e_i - e_j) = X_i ... X_{j-1}. With random rational X_k and eps the product
R_{gamma_1} ... R_{gamma_N} (rightmost acts first) is computed exactly for every
reflection ordering; BFP say it does not depend on the ordering.

Part 2 (the translation). The coefficient of y^{-1} in (R_{gamma_1}...R_{gamma_N})(x^{-1})
is compared with the sum, over the paths from x to y in the tilted Bruhat graph whose
labels increase for the REVERSED ordering, of the product of eps*p or eps*q along the
path (p on edges of weight 0, q on the others).

Part 3 (the consequence, as formal series). The number of marked paths of each length
and each weight, weights cut off at B in every coordinate, for every ordering.

usage: python3 rv_ybe.py n [B]
"""
import sys, random
from fractions import Fraction
from rv_core import *

n = int(sys.argv[1])
B = int(sys.argv[2]) if len(sys.argv) > 2 else 2
rng = random.Random(77)
P = perms(n)
ORD = all_reflection_orderings(n) if n <= 4 else \
    [lex_ordering(n), lex_ordering(n)[::-1]] + [random_reflection_ordering(n, rng) for _ in range(6)]
ID = tuple(range(1, n + 1))


def pinv(z):
    r = [0] * n
    for i, x in enumerate(z):
        r[x - 1] = i + 1
    return tuple(r)


def left_mul(i, j, w):
    """(t_ij w): exchange the VALUES i+1 and j+1 in the one-line notation"""
    a, b = i + 1, j + 1
    return tuple(b if x == a else (a if x == b else x) for x in w)


# ---------------- parts 1 and 2
X = [Fraction(rng.randint(2, 9), rng.randint(10, 19)) for _ in range(n - 1)]
eps = Fraction(rng.randint(1, 9), 7)


def E2(i, j):
    r = Fraction(1)
    for k in range(i, j):
        r *= X[k]
    return r


def apply_R(i, j, vec):
    out = dict(vec)
    e2 = E2(i, j)
    p, qq = 1 / (1 - e2), e2 / (1 - e2)
    for w, c in vec.items():
        tw = left_mul(i, j, w)
        coef = p if inv(tw) > inv(w) else qq
        out[tw] = out.get(tw, 0) + eps * coef * c
    return out


def product_on(order, x):
    vec = {pinv(x): Fraction(1)}
    for (i, j) in reversed(order):   # rightmost factor acts first
        vec = apply_R(i, j, vec)
    return vec


ref = None
p1 = p2 = 0
for o in ORD:
    table = {x: product_on(o, x) for x in P}
    if ref is None:
        ref = table
    if table != ref:
        p1 += 1
    # part 2: increasing paths for the reversed ordering
    orev = o[::-1]
    for x in P:
        f = {x: Fraction(1)}
        for (i, j) in orev:
            add = {}
            e2 = E2(i, j)
            for w, c in f.items():
                coef = 1 / (1 - e2) if w[i] < w[j] else e2 / (1 - e2)
                add[swap(w, i, j)] = eps * coef * c
            for y, c in add.items():
                f[y] = f.get(y, 0) + c
        got = {pinv(y): c for y, c in f.items()}
        if got != {k: v for k, v in table[x].items() if v != 0} and got != table[x]:
            p2 += 1
print(f"n={n}: {len(ORD)} reflection orderings. Part 1, product depends on the ordering: {p1}. "
      f"Part 2, coefficient != weighted path sum for the reversed ordering: {p2}.")


# ---------------- part 3
def marked(u, order):
    f = {(u, zero(n)): (1,)}
    for (i, j) in order:
        add = {}
        c = coroot(n, i, j)
        for (w, lam), p in f.items():
            x = swap(w, i, j)
            m = 0 if w[i] < w[j] else 1
            while True:
                lam2 = tuple(a + m * b for a, b in zip(lam, c))
                if max(lam2) > B:
                    break
                add[(x, lam2)] = padd(add.get((x, lam2), ()), pshift(p))
                m += 1
        for key, p in add.items():
            f[key] = padd(f.get(key, ()), p)
    return f


G = QBG(n)
ref = None
p3 = p4 = 0
starts = P if n <= 4 else rng.sample(P, 12)
for o in ORD:
    tab = {u: marked(u, o) for u in starts}
    if ref is None:
        ref = tab
    if tab != ref:
        p3 += 1
    # Claim 2: at the minimal weight the marked paths are the plain paths
    for u in starts:
        plain = tbg_pathsums(n, u, o)
        for v in P:
            d = G.wt(u, v)
            if max(d) <= B and tab[u].get((v, d), ()) != plain.get((v, d), ()):
                p4 += 1
print(f"Part 3, weights up to {B} in each coordinate, {len(starts)} start points: "
      f"marked-path counts depend on the ordering: {p3}; "
      f"Claim 2 (marked = plain at minimal weight) failures: {p4}.")
