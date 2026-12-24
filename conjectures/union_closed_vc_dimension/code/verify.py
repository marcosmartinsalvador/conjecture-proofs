#!/usr/bin/env python3
"""Tests of the theorem and of every step of PROOF.md on small union-closed families.

    python3 code/verify.py

1. The inequalities of steps 2, 3 and 4 for r(u,v), on a grid of about 640,000 pairs.
2. Steps 1 to 5 on random union-closed families. All conditional probabilities are found by
   listing the members, so nothing is sampled.
3. Families of VC dimension 3 with no element in more than 5/6 of the members: the theorem
   for fixed dimension is not true for the cheap reason that some element is in nearly all of them.
"""
import math
import random
from collections import defaultdict
from itertools import combinations

LN2 = math.log(2)


def e(t):
    return -t * math.log(t) if t > 0 else 0.0


def h(t):
    return e(t) + e(1 - t)


def r(u, v):
    return (1 - u) * e(v) + (1 - v) * e(u) - e(u + v - u * v)


def check_inequalities():
    small = [10 ** (-12 + 11 * k / 249) for k in range(250)]
    grid = small + [0.1 + 0.8 * k / 299 for k in range(1, 299)] + [1 - t for t in small]
    pairs = 0
    for u in grid:
        for v in grid:
            pairs += 1
            x, y = 1 - u, 1 - v
            assert abs(h(x * y) - (x * h(y) + y * h(x) - r(u, v))) < 1e-9
            assert r(u, v) <= min((1 - v) * e(u), (1 - u) * e(v), (u + v) * LN2) + 1e-9
    for K in (0.5, 0.2, 0.05, 0.01, 1e-3, 1e-5):
        for u in grid[::4]:
            for v in grid[::4]:
                bound = h(u) * h(v) / K + (K + LN2 / math.log(1 / K)) * (h(u) + h(v))
                assert r(u, v) <= bound + 1e-9
    print(f'steps 2, 3, 4: the bounds on r(u,v) hold on {pairs} pairs')


def union_closure(sets):
    family = {0}
    for a in sets:
        family |= {a | f for f in family}
    return family


def vc_dimension(family, n):
    d = 0
    for k in range(1, n + 1):
        sets = (sum(1 << i for i in c) for c in combinations(range(n), k))
        if any(len({f & s for f in family}) == 1 << k for s in sets):
            d = k
        else:
            break
    return d


def check_family(family, n):
    N, L, d = len(family), math.log(len(family)), vc_dimension(family, n)
    a, R = [], []
    share = max(sum(f >> i & 1 for f in family) for i in range(n)) / N
    union_sum = 0.0
    for i in range(n):
        classes = defaultdict(lambda: [0, 0])
        for f in family:
            c = classes[f & ((1 << i) - 1)]
            c[0] += 1
            c[1] += f >> i & 1
        law = [(c[0] / N, c[1] / c[0]) for c in classes.values()]
        absent = sum(p * (1 - u) for p, u in law)
        a.append(sum(p * h(u) for p, u in law))
        R.append(sum(p * q * r(u, v) for p, u in law for q, v in law))
        both = sum(p * q * h((1 - u) * (1 - v)) for p, u in law for q, v in law)
        assert abs(both - (2 * absent * a[i] - R[i])) < 1e-9             # step 2
        assert R[i] <= a[i] + 1e-12                                      # step 4
        if 0 < a[i] < 1:
            K = math.sqrt(a[i])
            assert R[i] <= a[i] ** 2 / K + 2 * a[i] * (K + LN2 / math.log(1 / K)) + 1e-12
        union_sum += both
    assert abs(sum(a) - L) < 1e-9
    count = defaultdict(int)
    for f in family:
        for g in family:
            count[f | g] += 1
    H_union = sum(e(c / N / N) for c in count.values())
    assert union_sum <= H_union + 1e-9 and H_union <= L + 1e-9           # step 1
    assert share >= 0.5 - sum(R) / (2 * L) - 1e-9                        # step 2
    total = 0.0
    for size, value in enumerate(sorted(a, reverse=True), 1):            # step 5
        total += value
        if size >= d:
            assert total <= d * math.log(math.e * size / d) + 1e-9
    assert share >= 0.5 - 5 * d / L * (1 + math.log(L / d)) - 1e-9       # the theorem
    return N, d


def check_random_families(rounds=2500):
    rnd = random.Random(1979)
    seen = []
    for _ in range(rounds):
        n, p = rnd.randint(2, 9), rnd.random()
        sets = [sum(1 << i for i in range(n) if rnd.random() < p) for _ in range(rnd.randint(1, 8))]
        family = union_closure(sets)
        if 2 <= len(family) <= 200:
            seen.append(check_family(family, n))
    print(f'steps 1 to 5: hold for {len(seen)} random families; most members '
          f'{max(N for N, _ in seen)}, VC dimensions {sorted({d for _, d in seen})}')


def check_five_sixths():
    for k in (2, 4, 6):
        points = [(c, i) for c in range(3) for i in range(k)]
        fan = [frozenset((c, i) for i in range(k)) for c in range(3)]
        closed = {frozenset(), frozenset(points), *fan, *(frozenset([p]) for p in points)}
        closed |= {fan[c] | {((c + 1) % 3, i)} for c in range(3) for i in range(k)}
        family = {frozenset(points) - s for s in closed}
        assert all(s | t in family for s in family for t in family)
        code = [sum(1 << j for j, p in enumerate(points) if p in s) for s in family]
        assert vc_dimension(code, len(points)) == 3
        most = max(sum(p in s for s in family) for p in points)
        assert most == 5 * k + 1 and len(family) == 6 * k + 5
        print(f'dimension 3, {len(family)} members: the most frequent element is in {most}')


if __name__ == '__main__':
    check_inequalities()
    check_random_families()
    check_five_sixths()
