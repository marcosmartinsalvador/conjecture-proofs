#!/usr/bin/env python3
"""Part B: exact arithmetic of the constants of PROOF.md sections 4, 5, 6 (and the small
numeric steps of sections 2 and 4), written from the text only.

All arithmetic is exact (ints / Fractions). Quantities of the form 2^j * s are handled as
polynomials in Z = 2^j*s (or Y = 2^t, or N = 2^M) with small rational coefficients; the sign
of a polynomial at the actual Z is decided exactly: by direct evaluation when Z has at most
EVALBITS bits, otherwise by the Cauchy root bound (if Z > 1 + max|a_i/a_n| the sign is that of
the leading coefficient), which is a proof, not an approximation. Floors (lambda_j) are taken
exactly using modular arithmetic.

Levels: if M <= ALLLEVELS every level j (or t) in the stated range is checked; otherwise a
dense sample: every level <= 3000, every level >= M-3000, every level within 3000 of k, t_1,
2k, 3k, and 3000 random levels.
"""
from fractions import Fraction as F
import math, random, sys, time

EVALBITS = 400000
ALLLEVELS = 30000
random.seed(1)

def ceil_log2(x):  # least integer k with 2^k >= x, x a positive Fraction
    k = 0
    while F(2) ** k < x: k += 1
    while k > 0 and F(2) ** (k - 1) >= x: k -= 1
    return k

class Res:
    def __init__(self): self.d = {}
    def rec(self, name, ok, margin, eq, where):
        e = self.d.setdefault(name, dict(n=0, fail=0, eq=0, minm=None, minwhere=None, failwhere=None))
        e['n'] += 1
        if not ok:
            e['fail'] += 1
            if e['failwhere'] is None: e['failwhere'] = where
        if eq: e['eq'] += 1
        if margin is not None and (e['minm'] is None or margin < e['minm']):
            e['minm'] = margin; e['minwhere'] = where

R = Res()

def zbits(Z): return Z[0].bit_length() + Z[1]
def zval(Z): return Z[0] << Z[1]
def poly_sign(coeffs, Z):
    """coeffs: dict deg->Fraction. Z = (base, shift) meaning base*2^shift. Exact sign of sum a_d Z^d."""
    cs = {d: c for d, c in coeffs.items() if c != 0}
    if not cs: return 0, 0.0
    Zexact = zval(Z) if zbits(Z) <= EVALBITS else None
    if Zexact is not None:
        val = sum(c * Zexact ** d for d, c in cs.items())
        return (1 if val > 0 else -1 if val < 0 else 0), None
    n = max(cs); an = cs[n]
    B = 1 + max([abs(c / an) for d, c in cs.items() if d != n] or [F(0)])
    blen = zbits(Z)
    if blen - 1 > B.numerator.bit_length() - B.denominator.bit_length() + 2:
        return (1 if an > 0 else -1), None
    raise RuntimeError("undecided sign")

def check_le(name, lhs, rhs, Z, where, strict=False):
    """lhs, rhs: dict deg->Fraction (polynomials in Z). Checks lhs <= rhs (or <)."""
    diff = {}
    for d, c in rhs.items(): diff[d] = diff.get(d, 0) + c
    for d, c in lhs.items(): diff[d] = diff.get(d, 0) - c
    sg, _ = poly_sign(diff, Z)
    ok = sg > 0 or (sg == 0 and not strict)
    # relative margin (rhs-lhs)/rhs : exact when Z small, else ratio of leading coefficients
    if zbits(Z) <= 4000:
        Zv = zval(Z)
        rv = sum(c * F(Zv) ** d for d, c in rhs.items()); dv = sum(c * F(Zv) ** d for d, c in diff.items())
        margin = (dv.numerator * rv.denominator) / (dv.denominator * rv.numerator) if rv != 0 else None
    else:
        n = max([d for d, c in diff.items() if c != 0] + [0])
        rn = rhs.get(n, 0)
        margin = float(diff.get(n, 0) / rn) if rn else None
    R.rec(name, ok, margin, sg == 0, where)
    return ok

def check_plain(name, lhs, rhs, where, strict=False):
    lhs, rhs = F(lhs), F(rhs)
    ok = lhs < rhs if strict else lhs <= rhs
    d = rhs - lhs
    margin = (d.numerator * rhs.denominator) / (d.denominator * rhs.numerator) if rhs != 0 else None
    R.rec(name, ok, margin, lhs == rhs, where)
    return ok

def levels(lo, hi, M, anchors):
    if hi < lo: return []
    if M <= ALLLEVELS: return range(lo, hi + 1)
    S = set()
    for a in [lo, hi] + anchors:
        for x in range(a - 3000, a + 3001):
            if lo <= x <= hi: S.add(x)
    for _ in range(3000): S.add(random.randint(lo, hi))
    return sorted(S)

def run(g, h, s_choice):
    K = F(g) * h
    k = ceil_log2(528 * K)
    cK = math.ceil(K)
    M = 64 * g * k * cK
    N = None  # 2^M, built only when needed (M bits)
    rho_exact = None
    if s_choice == 'M': s = M
    else:
        s = M * (3 * (1 << (M - 1)) + 2)   # M*rho, rho = 3N/2+2
    if s_choice == 'M':
        s_mod = lambda q: M % q
    else:
        s_mod = lambda q: (M % q) * ((3 * pow(2, M - 1, q) + 2) % q) % q
    for q in (7, 1000003, 2 ** 61 - 1):
        assert s_mod(q) == s % q
    huge_s = s.bit_length() > 100000
    # with huge s the positive terms c/s on the right-hand sides of Step 4 are dropped:
    # the remaining inequality is stronger, so if it holds the original holds (exact, sufficient)
    inv_s = (lambda c: F(0)) if huge_s else (lambda c: F(c) / s)
    t1 = ceil_log2(64 * K)
    u_sec6 = ceil_log2(8 * K)
    tag = f"g={g} h={h} K={K} k={k} M={M} s={s_choice}"
    # ---- section 4 constants
    check_plain("sec4: 2^k >= 528K", 528 * K, 2 ** k, tag)
    check_plain("sec4: k minimal (2^(k-1) < 528K)", 2 ** (k - 1), 528 * K, tag, strict=True)
    check_plain("sec4: M >= 32k", 32 * k, M, tag)
    check_plain("sec4: M >= 24kK", 24 * k * K, M, tag)
    check_plain("sec4: M >= 16K (lambda_j>=1 justification)", 16 * K, M, tag)
    check_plain("sec4: s >= M", M, s, tag)
    check_plain("sec4: t1 < k", t1, k, tag, strict=True)
    check_plain("sec4: k <= M", k, M, tag)
    check_plain("sec4: t1 <= M (Step 5 uses the claim at level M)", t1, M, tag)
    check_plain("sec4: 2^t1 >= 64K", 64 * K, 2 ** t1, tag)
    alpha = lambda j: F(2 * M + j, 2 * M)        # c_j = alpha(j) * 2^j * s
    def lam_frac(j):
        # c_j/(16K) = Z * alpha(j)/(16K) with Z = 2^j s ; fractional part exactly
        a = alpha(j) / (16 * K); p, q = a.numerator, a.denominator
        Zmod = (pow(2, j, q) * s_mod(q)) % q
        return F((Zmod * p) % q, q)          # floor = Z*a - frac
    anchors = [k, t1, 2 * k, 3 * k]
    # Step 3 first statement: lambda_j >= 1 and 2K lambda_j <= c_j/8 < |I|/8, all j in [0,M]
    for j in levels(0, M, M, anchors):
        Z = (s, j); w = f"{tag} j={j}"
        a = alpha(j); fr = lam_frac(j)
        lam = {1: a / (16 * K), 0: -fr}
        check_le("Step3: lambda_j >= 1", {0: F(1)}, lam, Z, w)
        check_le("Step3: 2K*lambda_j <= c_j/8", {1: 2 * K * a / (16 * K), 0: -2 * K * fr}, {1: a / 8}, Z, w)
        check_le("sec1: c_j <= (3/2) 2^j s", {1: a}, {1: F(3, 2)}, Z, w)
    # Step 3 claim arithmetic, j in [k, M]; Z = 2^(j-k) s
    for j in levels(k, M, M, anchors):
        Z = (s, j - k); w = f"{tag} j={j}"
        P = F(2 ** k)
        cj = {1: alpha(j) * P}; cjk = {1: alpha(j - k)}
        I = {1: alpha(j) * P, 0: F(1)}
        u = {1: alpha(j - k), 0: F(1)}
        # lambda_j exact: floor(c_j/(16K)); c_j/(16K) = Z * alpha(j) 2^k/(16K)
        a = alpha(j) * P / (16 * K); p, q = a.numerator, a.denominator
        fr = F(((pow(2, j - k, q) * s_mod(q)) % q * p) % q, q)
        lam = {1: a, 0: -fr}
        check_le("Step3: c_j >= 2^k c_{j-k}", {1: alpha(j - k) * P}, cj, Z, w)
        check_le("Step3: lambda_j >= 33 c_{j-k} - 1", {1: 33 * alpha(j - k), 0: F(-1)}, lam, Z, w)
        check_le("Step3: 33 c_{j-k} - 1 >= 16u", {1: 16 * alpha(j - k), 0: F(16)}, {1: 33 * alpha(j - k), 0: F(-1)}, Z, w)
        # gap edges between the 2^k sub-clusters of level j-k: literal sum over levels L in [j-k, j-1]
        tot = F(0)
        for L in range(j - k, j):
            tot += F(2 ** (j - L - 1)) * F(2 ** (L - (j - k))) / M     # (number of gaps)(2^L s/M), in units of Z=2^(j-k)s
        closed = F(k * 2 ** (k - 1), M)                               # k 2^(j-1) s / M in units of Z
        R.rec("Step3: gap edges between sub-clusters == k 2^(j-1) s/M", tot == closed, None, True, w)
        # and c_j - 2^k c_{j-k} equals those gap edges (cluster recursion)
        R.rec("Step3: c_j - 2^k c_{j-k} == gap edges", alpha(j) * P - alpha(j - k) * P == tot, None, True, w)
        check_le("Step3: gaps <= k|I|/(2M)", {1: tot}, {1: alpha(j) * P * k / (2 * M), 0: F(k, 2 * M)}, Z, w)
        check_le("Step3: k|I|/(2M) <= |I|/64", {1: alpha(j) * P * k / (2 * M), 0: F(k, 2 * M)}, {1: alpha(j) * P / 64, 0: F(1, 64)}, Z, w)
        check_le("Step3: 4u <= 8 c_{j-k}", {1: 4 * alpha(j - k), 0: F(4)}, {1: 8 * alpha(j - k)}, Z, w)
        check_le("Step3: 8 c_{j-k} <= 8 c_j / 2^k", {1: 8 * alpha(j - k)}, {1: 8 * alpha(j)}, Z, w)
        check_le("Step3: 8 c_j/2^k <= |I|/64", {1: 8 * alpha(j)}, {1: alpha(j) * P / 64, 0: F(1, 64)}, Z, w)
        check_le("Step3: 4u <= |I|/64", {1: 4 * alpha(j - k), 0: F(4)}, {1: alpha(j) * P / 64, 0: F(1, 64)}, Z, w)
        # 2u(|I|/lambda + 2) <= |I|(1/8 + 1/64)  <=>  2u(|I| + 2 lam) <= |I| lam (9/64)   (lam > 0)
        lhs = {}; rhs = {}
        def mul(p1, p2):
            out = {}
            for d1, c1 in p1.items():
                for d2, c2 in p2.items(): out[d1 + d2] = out.get(d1 + d2, 0) + c1 * c2
            return out
        def add(p1, p2):
            out = dict(p1)
            for d, c in p2.items(): out[d] = out.get(d, 0) + c
            return out
        def sc(p, c): return {d: v * c for d, v in p.items()}
        lhs = mul(sc(u, 2), add(I, sc(lam, 2)))
        rhs = sc(mul(I, lam), F(9, 64))
        check_le("Step3: 2u(|I|/lambda_j + 2) <= |I|(1/8+1/64)", lhs, rhs, Z, w)
        check_le("Step3: |I| >= 2^k u", {1: alpha(j - k) * P, 0: P}, I, Z, w)
        check_le("Step3: 2u|I|/lambda_j <= |I|/8 (i.e. lambda_j >= 16u)", {1: 16 * alpha(j - k), 0: F(16)}, lam, Z, w)
    check_plain("Step3: 3/4-1/8-1/64-1/64 > 1/2", F(1, 2), F(3, 4) - F(1, 8) - F(1, 64) - F(1, 64), tag, strict=True)
    # Step 4: recompute W(I) bound level by level; then the chain, t in [t1, M]
    Wlevels = set(range(t1, M + 1)) if M <= 2500 else set(x for x in levels(t1, M, M, anchors) if x <= t1 + 300 or x >= M - 50 or x % 997 == 0 or x in anchors)
    for t in levels(t1, M, M, anchors):
        w = f"{tag} t={t}"
        # unit U = 2^(t-1) s / M ; W/U
        Wsum = None
        if t not in Wlevels: pass
        elif t <= 20000:
            Sint = 0   # sum of counted steps, in units of s/M
            for L in range(0, t):
                if L + 1 > t - k:
                    Sint += 2 ** (t - L - 1) * 2 ** L                     # all 2^(t-L-1) gaps of level L, 2^L s/M each
                else:
                    i = (t - L - 1) // k                                   # largest i with t-ik >= L+1
                    assert i >= 1 and t - i * k >= L + 1 and t - (i + 1) * k < L + 1
                    # |N_i| <= 2^(ik-(i-1)); each member has 2^(t-ik-L-1) gaps of level L of 2^L s/M edges
                    Sint += 2 ** (i * k - (i - 1)) * 2 ** (t - i * k - L - 1) * 2 ** L
            Wsum = F(Sint, 2 ** (t - 1))
            how = "literal"
        else:
            # grouped by i (levels counted per i exactly), tail i>400 bounded by k*2^-(400-1)*2
            top = min(t, k)                     # levels L with L+1 > t-k, 0<=L<t
            Wsum = F(top)
            imax = t // k
            for i in range(1, min(imax, 400) + 1):
                # levels L served by i: L+1 <= t-ik and L+1 > t-(i+1)k (or i == imax: L >= 0)
                hiL = t - i * k - 1; loL = max(0, t - (i + 1) * k) if i < imax else 0
                cnt = max(0, hiL - loL + 1)
                Wsum += F(cnt, 2 ** (i - 1))
            if imax > 400: Wsum += F(k * 2, 2 ** 399)   # rigorous upper bound of the tail
            how = "grouped"
        if Wsum is not None:
            check_plain(f"Step4 (*): W(I) <= 3k 2^(t-1) s/M (recomputed, {how})", Wsum, 3 * k, w)
        # chain R(I) <= W + eta s 2^t + 2s <= |I|/(8K), eta = 1/(32K); divide by s, Y = 2^t
        Y = (1, t)
        eta = F(1, 32 * K)
        lhs = {1: F(3 * k, 2 * M) + eta, 0: F(2)}
        rhs = {1: alpha(t) / (8 * K), 0: inv_s(F(1, 8) / K)}
        check_le("Step4: 3k2^(t-1)s/M + eta 2^t s + 2s <= |I|/(8K)", lhs, rhs, Y, w)
        if Wsum is not None:
            lhsW = {1: Wsum / 2 * F(1, M) + eta, 0: F(2)}   # with the recomputed W instead of 3k...
            check_le("Step4: Wrecomputed + eta 2^t s + 2s <= |I|/(8K)", lhsW, rhs, Y, w)
        # intermediate links
        check_le("Step4: 3k2^(t-1)s/M <= (3k/2M)|I|", {1: F(3 * k, 2 * M)}, {1: F(3 * k, 2 * M) * alpha(t), 0: inv_s(F(3 * k, 2 * M))}, Y, w)
        check_le("Step4: 2s <= (2/2^t)|I|  (|I| > 2^t s)", {1: F(1)}, {1: alpha(t), 0: inv_s(1)}, Y, w, strict=True)
        check_le("Step4: 2/2^t <= 1/(32K)", {0: 64 * K}, {1: F(1)}, Y, w)
    check_plain("Step4: 3k/(2M) <= 1/(16K)", F(3 * k, 2 * M), 1 / (16 * K), tag)
    check_plain("Step4: 1/16+1/32+1/32 == 1/8", F(1, 16) + F(1, 32) + F(1, 32), F(1, 8), tag)
    # Lemma L displayed bounds, Step 5 ; polynomials in N (divide by s)
    Nx = (1, M)
    for eta in [F(0), F(1, 32 * K) / 2, F(1, 32 * K)]:
        w = f"{tag} eta={eta}"
        # Step 5: |pi| <= 2s + (*) at level M + eta N s ; (*) at t=M is 3k 2^(M-1) s/M = 3kNs/(2M)
        # (ηN + 3kN/(2M) + 2) <= (η + k/M + 2/N)(3N/2 + 2)  ; multiply by N
        lhs = {2: eta + F(3 * k, 2 * M), 1: F(2)}
        rhs = {2: (eta + F(k, M)) * F(3, 2), 1: (eta + F(k, M)) * 2 + 3, 0: F(4)}
        check_le("LemmaL: (eta N + 3kN/(2M) + 2)s <= (eta + k/M + 2/N)|A|", lhs, rhs, Nx, w)
        check_le("LemmaL: |A| = (3N/2+2)s >= (3/2)Ns", {1: F(3, 2)}, {1: F(3, 2), 0: F(2)}, Nx, w)
    # Section 5/6
    w = tag
    check_plain("sec6: k/M == 1/(64 g ceil K)", F(k, M), F(1, 64 * g * cK), w)
    R.rec("sec6: k/M == 1/(64 g ceil K) [equality expected]", F(k, M) == F(1, 64 * g * cK), None, True, w)
    # 2/N <= 1/(64 g ceilK) <=> 128 g ceilK <= 2^M
    check_plain("sec6: 2/N <= 1/(64 g ceil K)", 128 * g * cK, 2 ** min(M, 4000), w)
    for j in range(0, g):
        # eps_j = (j+1)(k/M + 2/N); exact with N=2^M when M small, else upper bound 2/N <= 2^(1-4000)
        if M <= 4000: two_over_N = F(2, 2 ** M)
        else: two_over_N = F(2, 2 ** 4000)   # rigorous upper bound, 2/N <= this
        eps = (j + 1) * (F(k, M) + two_over_N)
        check_plain("sec6: eps_j <= (j+1)/(32 g ceilK)", eps, F(j + 1, 32 * g * cK), f"{w} j={j}")
        check_plain("sec6: eps_j <= 1/(32K) for j<=g-1", eps, 1 / (32 * K), f"{w} j={j}")
    u = u_sec6
    check_plain("sec6: 2^u >= 8K", 8 * K, 2 ** u, w)
    check_plain("sec6: u <= k", u, k, w)
    check_plain("sec6: u <= M", u, M, w)
    # cluster X of level u: |X| = c_u + 1 with s = s_g (use s)
    cu = F(2 ** u * s * (2 * M + u), 2 * M)
    X = cu + 1
    check_plain("sec6: |X| > 2^u s", 2 ** u * s, X, w, strict=True)
    gapsX = F(u * 2 ** (u - 1) * s, M)
    # literal: gaps of X = sum over levels L<u of 2^(u-L-1) gaps of 2^L s/M
    lit = sum(F(2 ** (u - L - 1) * 2 ** L * s, M) for L in range(u))
    R.rec("sec6: gaps of X literal == u 2^(u-1) s/M", lit == gapsX, None, True, w)
    R.rec("sec6: c_u == 2^u s + gaps of X", cu == 2 ** u * s + lit, None, True, w)
    check_plain("sec6: gaps of X <= 2^u s/(128K)", gapsX, F(2 ** u * s) / (128 * K), w)
    DX = s * (F(2 ** u) / (25 * K) + 1)
    bound = 2 ** u * F(s) / (32 * K) + gapsX + s   # 2^u whole sub-atoms, gaps, last partial sub-atom
    check_plain("sec6: D(a1,x) <= 2^u s/(32K) + gaps + s <= D_X", bound, DX, w)
    check_plain("sec6: 2^u/(32K) + 2^u/(128K) <= 2^u/(25K)", F(2 ** u) / (32 * K) + F(2 ** u) / (128 * K), F(2 ** u) / (25 * K), w)
    m = math.ceil(DX)
    check_plain("sec6: ceil(D_X) <= D_X + 1", m, DX + 1, w)
    check_plain("sec6: K(D_X+1) <= 2^u s/25 + 2Ks", K * (DX + 1), F(2 ** u * s, 25) + 2 * K * s, w)
    check_plain("sec6: 2^u s/25 + 2Ks <= 2^u s/25 + 2^u s/4", F(2 ** u * s, 25) + 2 * K * s, F(2 ** u * s, 25) + F(2 ** u * s, 4), w)
    check_plain("sec6: 2^u s/25 + 2^u s/4 < 2^u s", F(2 ** u * s, 25) + F(2 ** u * s, 4), 2 ** u * s, w, strict=True)
    check_plain("sec6: K(D_X+1) < 2^u s  (the contradiction)", K * (DX + 1), 2 ** u * s, w, strict=True)
    check_plain("sec6: K*ceil(D_X) < |X|  (T2 at integer radius ceil D_X)", K * m, X, w, strict=True)
    check_plain("sec6: ceil(D_X) >= 1 (T2 needs m>=1)", 1, m, w)
    check_plain("sec6: n=g+1 >= 2 (top atom has generation >= 1 sub-atoms of gen g)", 2, g + 1, w)

def small_checks():
    # Lemma 1 arithmetic for r = 1..10^5
    for r in range(1, 100001):
        check_plain("G4: 2r+1+12r+6r <= 21r", 2 * r + 1 + 12 * r + 6 * r, 21 * r, f"r={r}")
        check_plain("G5: 2r+1+42r <= 45r", 2 * r + 1 + 42 * r, 45 * r, f"r={r}")
    for M in range(2, 40):
        N = 2 ** M; rho = F(3 * N, 2) + 2
        check_plain("coverage: N/(3N/2+2) < 2/3", F(N) / rho, F(2, 3), f"M={M}", strict=True)
        check_plain("sec1: sum_{i<N} 2^v(i) == MN/2", sum(2 ** ((i & -i).bit_length() - 1) for i in range(1, N)) if M <= 20 else M * N // 2, M * N // 2, f"M={M}")
        check_plain("G3(ii): rho > 2", 2, rho, f"M={M}", strict=True)
    check_plain("G2: sum_j (2/3)^j = 3", sum(F(2, 3) ** j for j in range(200)), 3, "200 terms", strict=True)
    # Step 1 count: ceil((R+1)/(2l+1)) <= R/(2l+1)+1 <= R/(2l)+1 ; (R/(2l)+1)*2Kl = K(R+2l)
    for Rr in range(0, 1501):
        for l in range(1, 151):
            c = -(-(Rr + 1) // (2 * l + 1))
            check_plain("Step1: ceil((R+1)/(2l+1)) <= R/(2l+1)+1", c, F(Rr, 2 * l + 1) + 1, f"R={Rr} l={l}")
            check_plain("Step1: R/(2l+1)+1 <= R/(2l)+1", F(Rr, 2 * l + 1) + 1, F(Rr, 2 * l) + 1, f"R={Rr} l={l}")

if __name__ == "__main__":
    t0 = time.time()
    gs = [1, 2, 3, 5, 10, 50]
    hs = [F(1), F(3, 2), F(2), F(3), F(29, 4), F(10), F(100)]
    import json
    if len(sys.argv) > 1: gs = [int(x) for x in sys.argv[1].split(',')]
    dump = sys.argv[2] if len(sys.argv) > 2 else None
    if not (len(sys.argv) > 3 and sys.argv[3] == 'nosmall'): small_checks()
    for g in gs:
        for h in hs:
            K = g * h; k = ceil_log2(528 * K); M = 64 * g * k * math.ceil(K)
            for sc in ['M', 'Mrho']:
                t1 = time.time()
                run(g, h, sc)
                print(f"done g={g} h={h} M={M} s={sc} levels={'all' if M <= ALLLEVELS else 'sampled'} ({time.time()-t1:.1f}s)", flush=True)
                if dump: json.dump(R.d, open(dump, 'w'))
    print("\n==== SUMMARY (name: count, fails, equalities, tightest relative margin, where) ====")
    for name, e in R.d.items():
        mm = f"{e['minm']:.6g}" if e['minm'] is not None else "-"
        print(f"{name}: n={e['n']} fail={e['fail']} eq={e['eq']} min_margin={mm} at [{e['minwhere']}]" + (f" FIRST FAIL [{e['failwhere']}]" if e['fail'] else ""))
    print(f"total time {time.time()-t0:.0f}s")
