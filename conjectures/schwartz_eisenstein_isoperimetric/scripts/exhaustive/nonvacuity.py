#!/usr/bin/env python3
"""Non-vacuity checks for s4check.py: counts how often item 8's 'exactly 2 folds'
case occurs (so the ray-edge clause is actually exercised). It enumerates all 2^(F-1)
colourings with no pruning, so (ring instances / nrings) also cross-checks the number of
good colourings found by the pruned backtracking in s4check.py."""
import sys, itertools
import s4check as S


def ring_stats(a, b):
    T = S.build(a, b)
    F = T['F']; esides = T['esides']; corners = T['corners']; cones = set(T['cones'])
    two = 0; total = 0
    # enumerate good colourings by brute force over all 2^(F-1) (small F only)
    for bits in itertools.product((0, 1), repeat=F - 1):
        col = (1,) + bits
        good = True
        for v, cnt in enumerate(corners):
            bk = sum(col[f] * m for f, m in cnt.items())
            if (v in cones and bk != 1) or (v not in cones and bk not in (0, 3, 6)):
                good = False; break
        if not good:
            continue
        fold = [col[s1] != col[s2] for s1, s2 in esides]
        for (ci, r, ring, rays) in T['rings']:
            k = sum(fold[e] for e in ring)
            total += 1
            if k == 2:
                two += 1
    return two, total


if __name__ == '__main__':
    for beta in [(1, 1), (0, 2), (1, 2), (0, 3), (2, 2), (1, 3)]:
        two, total = ring_stats(*beta)
        print(beta, 'ring instances', total, 'with exactly 2 folds', two, flush=True)
