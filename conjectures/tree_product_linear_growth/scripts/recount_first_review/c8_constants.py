# C8: exact arithmetic of the constants. Run: python3 c8_constants.py
from fractions import Fraction as F
import math, random

def ceil_log2(x):  # smallest integer k with 2^k >= x, x a positive Fraction
    k = 0
    while F(2) ** k < x: k += 1
    # also allow negatives not needed (x >= 1 here)
    return k

def le_with_2_over_N(a, T, M):
    """exact test a + 2/2^M <= T for Fractions a, T: iff q=T-a>0 and q*2^M >= 2."""
    q = T - a
    if q <= 0: return False
    p, r = q.numerator, q.denominator
    if M > r.bit_length() + 2: return True       # p*2^M >= 2^M > 4r >= 2r
    return p * 2 ** M >= 2 * r

def cj(j, s, M):  # c_j = 2^j s (1 + j/(2M)), exact
    return F(2 ** j * s * (2 * M + j), 2 * M)

hs = [F(1), F(3, 2), F(2), F(3), F(5), F(10), F('37.3'), F(100), F(1000)]
fails = []; rows = []
for g in range(1, 9):
    for h in hs:
        K = g * h; cK = math.ceil(K)
        k = ceil_log2(528 * K); M = 64 * g * k * cK
        t1 = ceil_log2(64 * K); u = ceil_log2(8 * K)
        tag = f"g={g} h={h} K={K} k={k} M={M} t1={t1} u={u}"
        def chk(name, cond):
            if not cond: fails.append(tag + " FAIL " + name)
        chk("a M>=32k", M >= 32 * k); chk("a M>=24kK", M >= 24 * k * K); chk("a M>=16K", M >= 16 * K); chk("a M>=64uK", M >= 64 * u * K)
        chk("b t1<k<=M", t1 < k <= M); chk("b u<=k", u <= k)
        chk("c 2^k>=528K", 2 ** k >= 528 * K); chk("c 2^k>=512", 2 ** k >= 512)
        chk("d k/M+2/N <= 1/(32 g ceilK)", le_with_2_over_N(F(k, M), F(1, 32 * g * cK), M))
        for j in range(g):
            # eps_j = (j+1)(k/M + 2/N) <= 1/(32K)  <=>  k/M + 2/N <= 1/(32K(j+1))
            chk(f"d eps_{j}", le_with_2_over_N(F(k, M), 1 / (32 * K * (j + 1)), M))
        chk("e 3k/(2M)<=1/(16K)", F(3 * k, 2 * M) <= 1 / (16 * K)); chk("e 2/2^t1<=1/(32K)", F(2, 2 ** t1) <= 1 / (32 * K))
        # (f): exact integer form. C_j := 2M c_j = 2^j s (2M+j).
        if M <= 20000: js = list(range(k, M + 1)); fmode = "all j"
        else:
            rnd = random.Random(g * 1000 + int(h * 10))
            nr = 300 if M <= 10**6 else 25
            js = sorted(set(list(range(k, k + 3001)) + [rnd.randint(k, M) for _ in range(nr)] + list(range(M - 3, M + 1))))
            fmode = f"{len(js)} j's (k..k+3000, {nr} random, M-3..M)"
        fok = True; p_, q_ = K.numerator, K.denominator
        for s in (M, 7 * M):
            for j in js:
                if j > 3000 + k and s == 7 * M: continue
                Cj = (s * (2 * M + j)) << j; Cb = (s * (2 * M + j - k)) << (j - k)
                f1 = Cj >= (Cb << k)
                fl = (Cj * q_) // (32 * M * p_)          # floor(c_j/(16K))
                f2 = fl * 2 * M >= 16 * (Cb + 2 * M)
                f3 = 256 * (Cb + 2 * M) <= Cj + 2 * M
                f4 = ((64 * k * s) << j) <= Cj + 2 * M
                if not (f1 and f2 and f3 and f4): fok = False; fails.append(tag + f" f j={j} s={s} {f1,f2,f3,f4}")
        rows.append(f"{tag}: (f) {fmode}, s in {{M, 7M}}: {'ok' if fok else 'FAIL'}")
        print(rows[-1], flush=True)

# (f) with s = M*rho, rho = 1.5*2^M+2, done for the small-M rows only is impossible (M >= 64*22);
# instead: all four inequalities are homogeneous in s except for the '+1' terms, and the '+1'
# terms only help or hurt by O(1) relative to c_{j-k} >= s; checked symbolically for s = M*rho
# at the smallest case j=k (worst for +1 terms) using rho exactly as a big int for the g=1,h=1 row.
g, h = 1, F(1); K = g * h; k = ceil_log2(528 * K); M = 64 * g * k * math.ceil(K); rho = 3 * 2 ** M // 2 + 2
s = M * rho
for j in [k, k + 1, k + 2, 2 * k, M // 2, M]:
    a, b = cj(j, s, M), cj(j - k, s, M)
    ok = a >= 2 ** k * b and math.floor(a / (16 * K)) >= 16 * (b + 1) and 4 * (b + 1) <= (a + 1) / 64 and F(k * 2 ** (j - 1) * s, M) <= (a + 1) / 64
    print(f"(f) s=M*rho, g=1,h=1, M={M}, j={j}: {'ok' if ok else 'FAIL'}")
    if not ok: fails.append(f"f with s=M*rho j={j}")

# (g)
print("(g)", F(1, 32) + F(1, 128) <= F(1, 25), F(1, 25) + F(1, 4) < 1)
if not (F(1, 32) + F(1, 128) <= F(1, 25) and F(1, 25) + F(1, 4) < 1): fails.append("g")
# (h)
bad = [(R, l) for R in range(0, 3001) for l in range(1, 401) if -(-(R + 1) // (2 * l + 1)) > F(R, 2 * l) + 1]
print("(h) grid R=0..3000, lambda=1..400: violations", len(bad), bad[:5])
fails += [f"h {x}" for x in bad]
print("TOTAL FAILS:", len(fails)); print("\n".join(fails[:50]))
