#!/usr/bin/env python3
"""Check Proposition 2 (rank-2 families with about 2n layers) from the definitions,
and the vertex and edge counts used in PROOF.md."""
import sys
from families import graph_family, check, size

bad = 0
for B in range(2, 9):
    for T in list(range(1, 40)) + [50, 97, 200, 2 * B * B, 4 * B * B * B]:
        L = graph_family(B, T)
        n, f, t = size(L)
        res = check(L, flag=False)
        nb = T / 2 + T / (2 * B) + 2 * B      # bound on the vertices claimed in PROOF.md
        fb = (2 * B - 1) * n                    # bound on the edges claimed in PROOF.md
        ok = (res == "ok" and t == T and n <= nb and f <= fb)
        if not ok:
            bad += 1
            print("FAIL B=%d T=%d: n=%d (bound %.1f) f=%d (bound %d) %s" % (B, T, n, nb, f, fb, res))
    L = graph_family(B, 4 * B * B * B)
    n, f, t = size(L)
    print("B=%d T=%d: n=%d vertices, %d edges, %d layers, layers/n = %.4f, 2n - layers = %d" % (B, t, n, f, t, t / n, 2 * n - t), flush=True)
print("ALL OK" if not bad else "%d FAILURES" % bad)
