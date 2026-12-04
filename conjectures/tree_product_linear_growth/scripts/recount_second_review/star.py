#!/usr/bin/env python3
"""Part B, corrected rerun of the (*) check of Step 4 for levels t > 20000.

consts.py computed W(I)/(2^(t-1)s/M) for t > 20000 'grouped by i' and then ADDED a crude
upper bound 2k/2^399 for the tail i > 400. The true value is 3k minus an amount smaller than
that, so the crude bound pushed the sum above 3k: those 3024 'failures' are an artifact of
the bound, not of PROOF.md. Here the tail is summed exactly instead:
  for i <= min(imax,400): cnt_i counted explicitly from the level ranges;
  for 400 < i < imax: cnt_i = k (the range [t-(i+1)k, t-ik-1] has k levels and lies in [0,t));
  for i = imax: cnt_imax = t - imax*k levels (L = 0 .. t-imax*k-1);
  sum_{i=a}^{b} k 2^-(i-1) = k (2^-(a-2) - 2^-(b-1))  (finite geometric sum, exact).
The grouped formula is first validated against the literal per-level loop for t <= 20000.
Same (g,h) grid and same sampled t as consts.py.
"""
from fractions import Fraction as F
import math, random, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
import consts

def literal(t, k):
    Sint = 0
    for L in range(0, t):
        if L + 1 > t - k: Sint += 2 ** (t - 1)
        else:
            i = (t - L - 1) // k
            Sint += 2 ** (i * k - (i - 1)) * 2 ** (t - i * k - L - 1) * 2 ** L
    return F(Sint, 2 ** (t - 1))

def grouped(t, k):
    top = min(t, k); W = F(top)
    imax = t // k
    if imax == 0: return W
    for i in range(1, min(imax - 1, 400) + 1):
        hiL = t - i * k - 1; loL = t - (i + 1) * k
        assert loL >= 0
        W += F(hiL - loL + 1, 2 ** (i - 1))
    if imax - 1 > 400:
        a, b = 401, imax - 1
        W += k * (F(1, 2 ** (a - 2)) - F(1, 2 ** (b - 1)))
    cnt = t - imax * k            # levels L = 0 .. t-imax*k-1 are served by i = imax
    W += F(cnt, 2 ** (imax - 1))
    return W

if __name__ == "__main__":
    random.seed(1)
    # validation of grouped() against literal()
    nval = 0
    for k in (10, 13, 16, 22):
        for t in list(range(1, 400)) + [997, 1500, 4000, 9973]:
            assert grouped(t, k) == literal(t, k), (t, k); nval += 1
    print(f"grouped == literal on {nval} (t,k) pairs")
    gs = [1, 2, 3, 5, 10, 50]
    hs = [F(1), F(3, 2), F(2), F(3), F(29, 4), F(10), F(100)]
    n = 0; fails = 0; minm = None
    for g in gs:
        for h in hs:
            K = g * h; k = consts.ceil_log2(528 * K); M = 64 * g * k * math.ceil(K)
            t1 = consts.ceil_log2(64 * K)
            if M <= 2500: continue
            anchors = [k, t1, 2 * k, 3 * k]
            random.seed(1)
            Wl = set(x for x in consts.levels(t1, M, M, anchors) if x <= t1 + 300 or x >= M - 50 or x % 997 == 0 or x in anchors)
            for t in sorted(Wl):
                if t <= 20000: continue
                W = grouped(t, k); n += 1
                ok = W <= 3 * k
                if not ok: fails += 1; print("FAIL", g, h, t)
                m = float((3 * k - W) / (3 * k)) if W != 3 * k else 0.0
                minm = m if minm is None or m < minm else minm
            for t in (M,):           # always include the top level
                W = grouped(t, k); n += 1
                if not W <= 3 * k: fails += 1; print("FAIL", g, h, t)
            print(f"g={g} h={h} M={M}: done", flush=True)
    print(f"(*) grouped exact, t > 20000: {n} checks, {fails} failures, smallest relative margin {minm}")
