#!/usr/bin/env python3
"""Arithmetic of PROOF.md, Theorem 3 (no family is checked here; see test_blowup.py).

For B = 2..40 build the graph family of Proposition 2 with T = 2*B*B layers, read off
its true numbers of vertices n and edges f, and compute the size of its blow-up with
s = B*B:  m = n*s + f vertices and s*(T+1) - 1 layers.  PROOF.md claims
      n <= T/2 + T/(2B) + 2B,   f <= (2B-1)*n,   layers >= (2 - 10/B) * m.
"""
from families import graph_family, size

bad = 0
for B in range(2, 41):
    T = 2 * B * B
    s = B * B
    n, f, t = size(graph_family(B, T))
    m = n * s + f
    lay = s * (T + 1) - 1
    ok = (t == T and n <= T / 2 + T / (2 * B) + 2 * B and f <= (2 * B - 1) * n and lay * B >= (2 * B - 10) * m)
    bad += not ok
    if B <= 10 or B % 5 == 0:
        print("B=%2d: base n=%5d f=%7d T=%5d | blow-up s=%4d: m=%9d layers=%10d  layers/m=%.4f  (2 - 10/B = %.4f)%s" % (
            B, n, f, T, s, m, lay, lay / m, 2 - 10 / B, "" if ok else "  <-- FAIL"))
print("ALL OK" if not bad else "%d FAILURES" % bad)
