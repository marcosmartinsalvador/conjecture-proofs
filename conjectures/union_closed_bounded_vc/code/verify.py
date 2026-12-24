#!/usr/bin/env python3
"""Tests of the steps of PROOF.md on numbers and on small families. Needs numpy; runs in about half a minute.

1. The four facts on one split (section 1, step 1) and the inequality of section 2, on random numbers.
2. The loss K(mu) = sum_i c_i(mu)^2 for the uniform law and for the largest value that a search finds.
3. Step 2, "a cheap cell looks like the whole family", at the laws found by the search. The search only comes near the
   maximum, so a small excess over 1 would be no contradiction.
"""
import math
import numpy as np

e = lambda t: -t * math.log(t) if t > 0 else 0.0
r = lambda u, v: (1 - u) * e(v) + (1 - v) * e(u) - e(u + v - u * v)
g = lambda a, b: math.sqrt(min(a, b) * (a + b))
D = lambda a, b: 3 * b / g(a, b) if min(a, b) > 0 else 0.0


def split_facts(rng, rounds=100000):
    worst = [0.0] * 5
    for x, y, q, z in zip(10 ** rng.uniform(-8, 0, rounds), 10 ** rng.uniform(-8, 0, rounds), rng.random(rounds), rng.random(rounds)):
        p, root = q * x, g(x, y) / (x + y)
        worst[0] = max(worst[0], (g(x, y) - g(x - p, y)) / (p * D(x, y)))
        worst[1] = max(worst[1], (x * D(x, y) + y * D(y, x)) / (6 * g(x, y)))
        worst[2] = max(worst[2], (x * D(x, y) ** 2 + y * D(y, x) ** 2) / (9 * (x + y)))
        worst[3] = max(worst[3], D(x, y) * root / 3)
        u, v = (x, y) if z < .5 else (1 - x, y)
        worst[4] = max(worst[4], r(u, v) / (2 * math.log(2) * math.sqrt(min(u, 1 - u) * min(v, 1 - v))))
    return worst


def cells(F, n):
    """for each time i the cells that i splits: (members without i, members with i)"""
    out = []
    for i in range(n):
        d = {}
        for k, f in enumerate(F):
            d.setdefault(f & ((1 << i) - 1), ([], []))[f >> i & 1].append(k)
        out.append(list(d.values()))
    return out


def cvec(mu, ce):
    return np.array([sum(g(mu[z].sum(), mu[o].sum()) for z, o in lev) for lev in ce])


def ascend(mu, ce, c):
    """one step of the search: more weight where it raises K"""
    G = np.zeros(len(mu))
    for i, lev in enumerate(ce):
        for z, o in lev:
            a, b = mu[z].sum(), mu[o].sum()
            if min(a, b) <= 1e-300:
                continue
            q = math.sqrt(min(a, b) / (a + b))
            half = .5 if abs(a - b) < 1e-9 * (a + b) else 1.0
            G[z] += c[i] * .5 * (q + (half / q if a <= b or half < 1 else 0))
            G[o] += c[i] * .5 * (q + (half / q if b < a or half < 1 else 0))
    mu = mu * (G / (c ** 2).sum()) ** .5
    return mu / mu.sum()


def search(F, n, rounds=300):
    ce, mu, best = cells(F, n), np.ones(len(F)) / len(F), (0, None)
    start = (cvec(mu, ce) ** 2).sum()
    for _ in range(rounds):
        c = cvec(mu, ce)
        if (c ** 2).sum() > best[0]:
            best = ((c ** 2).sum(), mu.copy())
        mu = ascend(mu, ce, c)
    return start, best[0], best[1]


def cheap_cells(F, n, mu):
    """largest value of |b - c|^2 / (2 * cost) over the cells of mass at least 1/1000, after time 0"""
    ce = cells(F, n)
    c = cvec(mu, ce)
    cost, root = np.zeros(len(F)), np.zeros((n, len(F)))
    for i, lev in enumerate(ce):
        for z, o in lev:
            a, b = mu[z].sum(), mu[o].sum()
            if a + b > 0:
                root[i, z + o] = g(a, b) / (a + b)
    worst = 0.0
    for i, lev in enumerate(ce):
        for z, o in lev:
            C = z + o
            p = mu[C].sum()
            if p >= 1e-3 and cost[C[0]] > 1e-9:
                far = ((root[i:, C] @ mu[C] / p - c[i:]) ** 2).sum()
                worst = max(worst, far / (2 * cost[C[0]]))
        for z, o in lev:
            a, b = mu[z].sum(), mu[o].sum()
            cost[z] += c[i] * D(a, b)
            cost[o] += c[i] * D(b, a)
    return worst


chain = lambda n: ([(1 << k) - 1 for k in range(n + 1)], n)
points = lambda n: ([0] + [1 << k for k in range(n)], n)
times = lambda A, B: ([x | y << A[1] for x in A[0] for y in B[0]], A[1] + B[1])


def shuffled(A, rng):
    p = rng.permutation(A[1])
    return [sum(1 << int(p[j]) for j in range(A[1]) if x >> j & 1) for x in A[0]], A[1]


if __name__ == '__main__':
    rng = np.random.default_rng(1)
    print('Largest left side / right side; every number must be at most 1:')
    for name, x in zip(['drop of g', 'mean cost', 'mean square cost', 'cost against root share', 'inequality of section 2'], split_facts(rng)):
        print('  %-26s %.6f' % (name, x))
        assert x <= 1 + 1e-6
    print('K for the uniform law, the largest K found, and the test of step 2 (at most 1):')
    rows = [('chain of 9', chain(8)), ('chain of 33', chain(32)), ('chain of 129', chain(128)), ('33 points', points(32)), ('129 points', points(128)),
            ('chain of 65, shuffled', shuffled(chain(64), rng)), ('two chains of 9', times(chain(8), chain(8))),
            ('two chains of 17', times(chain(16), chain(16))), ('two chains of 9, shuffled', shuffled(times(chain(8), chain(8)), rng)),
            ('points times chain', times(points(12), chain(12))), ('cube on 5', (list(range(32)), 5))]
    for name, (F, n) in rows:
        s, K, mu = search(F, n)
        t = cheap_cells(F, n, mu)
        print('  %-26s %.3f  %.3f  %.3f' % (name, s, K, t))
        assert t <= 1.01
