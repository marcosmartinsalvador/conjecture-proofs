#!/usr/bin/env python3
"""Tests of the steps of PROOF.md on numbers and on small families. Needs numpy; runs in under a minute.

1. The loss at one element (section A): r <= 4 sqrt(uv) if u, v <= 1/2, and r <= 2 h(u) h(v) if one of them is at least 1/2.
2. The two sums, sum a_i^2 and sum c_i^2, divided by q ln(q+1), where q is the size of the largest matching.
3. Step B2, the entropy of the hit pattern, for random intervals and random blocks.
4. Step B4, first bound: theta * sum t_i ln(1/t_i) <= H(X).
"""
import math
import numpy as np

e = lambda t: -t * math.log(t) if t > 0 else 0.0
h = lambda t: e(t) + e(1 - t)
r = lambda u, v: (1 - u) * h(v) + (1 - v) * h(u) - h((1 - u) * (1 - v))


def shares(M):
    """u[x, i] = share of the members containing element i among those that agree with member x before i"""
    N, n = M.shape
    lab, u = np.zeros(N, dtype=int), np.zeros((N, n))
    for i in range(n):
        size = np.bincount(lab)
        yes = np.bincount(lab, weights=M[:, i])
        u[:, i] = (yes / np.maximum(size, 1))[lab]
        _, lab = np.unique(2 * lab + M[:, i], return_inverse=True)
    return u


def entropy(rows):
    _, c = np.unique(rows, axis=0, return_counts=True)
    p = c / c.sum()
    return float(-(p * np.log(p)).sum())


def matching(M):
    """size of the largest set of elements that members pick out one at a time (search with pruning; small cases only)"""
    N, n = M.shape
    best = 0

    def go(start, chosen):
        nonlocal best
        best = max(best, len(chosen))
        for i in range(start, n):
            s = chosen + [i]
            sub = M[:, s]
            one = sub[sub.sum(1) == 1]
            if len(s) == 1 and M[:, i].any() or len(one) and one.any(0).all():
                go(i + 1, s)
    go(0, [])
    return best


def chains(k, m):
    """k chains with m elements each: all products of initial segments"""
    grid = np.array(np.meshgrid(*[np.arange(m + 1)] * k)).reshape(k, -1).T
    return np.concatenate([(np.arange(m)[None, :] < grid[:, j:j + 1]) for j in range(k)], axis=1).astype(int)


def arcs(m):
    """unions of arcs of length m on a ring of 2m + 1 points: arcs of length m or more, and everything"""
    n = 2 * m + 1
    rows = [[1 if (x - s) % n < l else 0 for x in range(n)] for l in range(m, n) for s in range(n)] + [[1] * n]
    return np.array(rows)


def closed(rng, n, gens, size):
    """union-closed family from random generators"""
    G = [0] + [sum(1 << int(x) for x in rng.choice(n, size, replace=False)) for _ in range(gens)]
    F = {0}
    for g in G:
        F |= {f | g for f in F}
    F = sorted(F)
    return np.array([[f >> i & 1 for i in range(n)] for f in F])


def shuffle(M, rng):
    return M[:, rng.permutation(M.shape[1])]


def sums(M):
    u = shares(M)
    H = np.vectorize(h)(u)
    w = np.where(u <= .5, u, 0)
    return (H.mean(0) ** 2).sum(), (np.sqrt(w).mean(0) ** 2).sum(), w


def b2(M, w, rng, theta, lam, J):
    """left side / right side of B2 (right side = the entropy of the hit pattern)"""
    N, n = M.shape
    t = np.sort(w, axis=0)[N - math.ceil(theta * N - 1e-9)]
    use = [i for i in range(n) if 0 < t[i] <= lam]
    if not use:
        return 0.0
    parts, cur, tot = [], [], 0.0
    for i in use:
        if tot + t[i] > lam:
            parts.append(cur)
            cur, tot = [], 0.0
        cur.append(i)
        tot += t[i]
    parts.append(cur)
    cols, left = [], 0.0
    for I in parts:
        b = rng.integers(0, J, len(I))
        for k in set(b):
            block = [i for i, c in zip(I, b) if c == k]
            hit = M[:, block].any(1)
            cols.append(hit)
            for i in block:
                left += t[i] * ((w[:, i] >= t[i]) & ~hit).mean()
    H = entropy(np.array(cols).T.astype(int))
    return .5 * math.log(1 / lam) * left / H if H > 0 else 0.0


def b4(M, w, theta):
    N = len(M)
    t = np.sort(w, axis=0)[N - math.ceil(theta * N - 1e-9)]
    return theta * sum(e(x) for x in t) / entropy(M)


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    worst = [0.0, 0.0]
    for x, y, s in zip(10 ** rng.uniform(-8, 0, 200000) / 2, 10 ** rng.uniform(-8, 0, 200000) / 2, rng.random(200000)):
        worst[0] = max(worst[0], r(x, y) / (4 * math.sqrt(x * y)))
        v = y if s < .5 else 1 - y
        if x > 1e-6 and y > 1e-6:       # below that the rounding error is larger than r
            worst[1] = max(worst[1], r(1 - x, v) / (2 * h(x) * h(v)))
    print('Largest left side / right side in section A (at most 1): %.4f and %.4f' % tuple(worst))
    assert max(worst) <= 1 + 1e-6
    fam = [('one chain of 65', chains(1, 64), 1), ('one chain of 1025', chains(1, 1024), 1), ('three chains of 13', chains(3, 12), 3), ('four chains of 6', chains(4, 5), 4),
           ('six chains of 4', chains(6, 3), 6), ('all subsets of 10 points', chains(10, 1), 10), ('arcs, 21 points', arcs(10), None), ('arcs, 61 points', arcs(30), None)]
    fam += [('closed, seed %d' % k, closed(rng, 12, 9, 3 + k % 3), None) for k in range(4)]
    print('%-26s %6s %3s | sum a^2 and sum c^2 over q ln(q+1) | largest left/right in B2 and B4 (at most 1)' % ('family, elements shuffled', 'sets', 'q'))
    for name, M, q in fam:
        q = q or matching(M)
        A = C = B2 = B4 = 0.0
        for _ in range(3):
            S = shuffle(M, rng)
            a, c, w = sums(S)
            A, C = max(A, a), max(C, c)
            for theta in (1, .5, .25, .1):
                B4 = max(B4, b4(S, w, theta))
                for lam in (.5, .2, .05):
                    for J in (1, 2, 5, 50):
                        B2 = max(B2, b2(S, w, rng, theta, lam, J))
        d = q * math.log(q + 1)
        print('%-26s %6d %3d | %8.3f %8.3f | %8.3f %8.3f' % (name, len(M), q, A / d, C / d, B2, B4))
        assert A <= 34 * d and C <= 16800 * d and B2 <= 1 + 1e-9 and B4 <= 1 + 1e-9
    print('ALL OK')
