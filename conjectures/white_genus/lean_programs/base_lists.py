#!/usr/bin/env python3
"""Base lists for n = 1, m = 3 (mod 4), l = m + 1 (used by the Lean files BaseList.lean,
C2Base.lean, C2F4.lean, C2F0.lean, C2Small.lean; see LEAN_NOTES.md).

A base list on Z_M (M = m + 1, divisible by 4) is a cyclic list P of all the residues such
that (1) the steps P[i+1] - P[i] are all the nonzero residues once, and M/2 twice; (2) with
mu the pairing of each position with the position of the opposite step (the two positions
with step M/2 are paired with each other), the map i -> mu(i) + 1 is one cycle. The
translates of such a list are a quadrangular embedding of K_{M,M}, and with the residue 0 as
the single vertex of the third part, a triangle-and-quadrangle embedding of K_{M,M-1,1}.

Two families found by a computer search on 18 December 2026 (lists made of four zigzag runs):
F4 for M = 8q + 4 (q >= 0) and F0 for M = 8q (q >= 2). M = 8 has 64 lists, none in these
families; the Lean file uses 0, 1, 3, 7, 4, 2, 6, 5.

This script re-checks, for every M up to MMAX (default 400): conditions (1) and (2), the
formula for the inverse position, the closed form of mu, and the closed form of the orbit of
the position 0 (F0: closed forms for q >= 5 only). Run: python3 base_lists.py [MMAX]
"""
import sys
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400

def check(M, steps):            # verbatim logic of blocks.check
    h = M//2
    if len(steps) != M: return False
    cnt = {}
    for i, d in enumerate(steps):
        d %= M
        if d == 0: return False
        cnt.setdefault(d, []).append(i)
    for d in range(1, M):
        if d == h:
            if len(cnt.get(d, [])) != 2: return False
        elif len(cnt.get(d, [])) != 1: return False
    P = [0]
    for d in steps[:-1]: P.append((P[-1] + d) % M)
    if len(set(P)) != M: return False
    if (P[-1] + steps[-1]) % M != 0: return False
    mu = [0]*M
    for d in range(1, M):
        if d == h:
            a, b = cnt[d]; mu[a] = b; mu[b] = a
        else:
            mu[cnt[d][0]] = cnt[(M - d) % M][0]
    i = 0; n = 0
    while True:
        i = (mu[i] + 1) % M; n += 1
        if i == 0: break
    return n == M

def table(rows, q, M, n):
    """rows: (a, b, e0, s0, e1, s1) as functions of q. On positions j in [a,b], with
    t = j - a: t = 2k -> e0 + s0*k, t = 2k+1 -> e1 + s1*k (mod M)."""
    f = [None]*n
    for row in rows:
        a, b, e0, s0, e1, s1 = [g(q) for g in row]
        for j in range(a, b+1):
            t = j - a; k = t//2
            assert f[j] is None
            f[j] = ((e0 + s0*k) if t % 2 == 0 else (e1 + s1*k)) % M
    assert None not in f
    return f

C = lambda c: (lambda q: c)
L = lambda c1, c0: (lambda q: c1*q + c0)

# ---------------- family F0: M = 8q ----------------
F0_P = [  # 4 zigzag runs, slopes +-1
    (C(0),       L(2,-1), C(0),    C(-1), C(1),     C(1)),
    (L(2,0),     L(4,-2), L(5,0),  C(1),  L(3,0),   C(-1)),
    (L(4,-1),    L(6,-3), L(4,0),  C(1),  L(4,-1),  C(-1)),
    (L(6,-2),    L(8,-1), L(1,1),  C(1),  L(7,0),   C(-1)),
]
def F0_pos(x, q):
    if x == 0: return 0
    if 1 <= x <= q: return 2*x - 1
    if q+1 <= x <= 2*q+1: return 2*x + 4*q - 4
    if 2*q+2 <= x <= 3*q: return 8*q + 1 - 2*x
    if 3*q+1 <= x <= 4*q-1: return 12*q - 2 - 2*x
    if 4*q <= x <= 5*q-1: return 2*x - 4*q - 1
    if 5*q <= x <= 6*q-1: return 2*x - 8*q
    if 6*q <= x <= 7*q: return 20*q - 1 - 2*x
    return 16*q - 2*x                      # 7q+1 <= x <= 8q-1
F0_MU = [   # valid for q >= 5 (M >= 40); 4-position blocks are the isolated irregular spots
    (C(0),      L(2,-3), L(4,-1), C(2),      L(4,0),   C(2)),
    (L(2,-2),   L(2,1),  L(4,-2), L(-4,1),   L(8,-3),  L(-2,1)),
    (L(2,2),    L(4,-3), L(6,-1), C(2),      L(6,0),   C(2)),
    (L(4,-2),   L(4,1),  L(2,-2), L(-2,3),   C(0),     C(2)),
    (L(4,2),    L(6,-4), C(3),    C(2),      C(4),     C(2)),
    (L(6,-3),   L(6,0),  L(8,-5), L(2,7),    L(2,1),   C(2)),
    (L(6,1),    L(8,-6), L(2,4),  C(2),      L(2,5),   C(2)),
    (L(8,-5),   L(8,-2), L(6,-3), L(-4,2),   L(8,-2),  C(-2)),
    (L(8,-1),   L(8,-1), L(2,0),  C(0),      C(0),     C(0)),
]
F0_ORB = [  # j-th position visited by T from 0; valid for q >= 5
    (C(0),      L(2,-2), C(0),    C(2),      L(4,0),   C(2)),
    (L(2,-1),   L(4,-3), L(4,-1), C(2),      C(1),     C(2)),
    (L(4,-2),   L(4,1),  L(8,-4), L(2,5),    L(8,-1),  L(-2,0)),
    (L(4,2),    L(6,-3), L(2,3),  C(2),      L(6,1),   C(2)),
    (L(6,-2),   L(8,-5), L(6,-2), C(2),      L(2,2),   C(2)),
    (L(8,-4),   L(8,-1), L(2,-1), L(-2,-2),  L(8,-2),  L(2,2)),
]

# ---------------- family F4: M = 8q+4 ----------------
F4_P = [  # 4 zigzag runs of length 2q+1, slopes +-1; antipodal: P[j+h] = h+1 - P[j]
    (C(0),      L(2,0),  C(0),     C(-1), C(1),      C(1)),
    (L(2,1),    L(4,1),  L(3,2),   C(-1), L(5,4),    C(1)),
    (L(4,2),    L(6,2),  L(4,3),   C(1),  L(4,2),    C(-1)),
    (L(6,3),    L(8,3),  L(1,1),   C(1),  L(-1,-1),  C(-1)),
]
def F4_pos(x, q):
    if x == 0: return 0
    if 1 <= x <= q: return 2*x - 1
    if q+1 <= x <= 2*q+1: return 2*x + 4*q + 1
    if 2*q+2 <= x <= 3*q+2: return 8*q + 5 - 2*x
    if 3*q+3 <= x <= 4*q+2: return 12*q + 7 - 2*x
    if 4*q+3 <= x <= 5*q+3: return 2*x - 4*q - 4
    if 5*q+4 <= x <= 6*q+3: return 2*x - 8*q - 6
    if 6*q+4 <= x <= 7*q+3: return 20*q + 10 - 2*x
    return 16*q + 8 - 2*x                  # 7q+4 <= x <= 8q+3
# F4: mu(j) = j + h, T(j) = j + h + 1, orbit_j = j*(h+1) mod M  (gcd(h+1, M) = 1)

def actual_mu(P):
    M = len(P); h = M//2
    d = [(P[(i+1) % M] - P[i]) % M for i in range(M)]
    where = {}
    for i, v in enumerate(d): where.setdefault(v, []).append(i)
    return d, [([x for x in where[h] if x != i][0] if v == h else where[(-v) % M][0])
               for i, v in enumerate(d)]

def orbit(mu):
    M = len(mu); o = [0]
    while (mu[o[-1]] + 1) % M != 0: o.append((mu[o[-1]] + 1) % M)
    return o

fails = []
for M in range(4, MMAX+1, 4):
    h = M//2
    if M % 8 == 4:
        q = (M-4)//8; P = table(F4_P, q, M, M)
        posf = lambda x: F4_pos(x, q)
        muf = [(j + h) % M for j in range(M)]
        orbf = [(j*(h+1)) % M for j in range(M)]
        tag = 'F4'
    else:
        q = M//8
        if q < 2: continue                   # M = 8: family starts at M = 16
        P = table(F0_P, q, M, M)
        posf = lambda x: F0_pos(x, q)
        muf = table(F0_MU, q, M, M) if q >= 5 else None
        orbf = table(F0_ORB, q, M, M) if q >= 5 else None
        tag = 'F0'
    d, mu = actual_mu(P)
    ok = check(M, d)
    ok_pos = all(posf(P[j]) == j for j in range(M)) and all(P[posf(x)] == x for x in range(M))
    ok_mu = muf is None or muf == mu
    o = orbit(mu)
    ok_orb = orbf is None or orbf == o
    if M % 8 == 4:
        ok_anti = all((P[(j+h) % M] + P[j]) % M == (h+1) % M for j in range(M))
    else:
        ok_anti = True
    if not (ok and ok_pos and ok_mu and ok_orb and ok_anti and len(o) == M):
        fails.append((M, tag, ok, ok_pos, ok_mu, ok_orb, ok_anti))
print("checked M = 4..%d (M%%4==0, M != 8); failures:" % MMAX, fails)
print("F0 mu/orbit closed forms checked for M >= 40; M = 16, 24, 32 checked by direct computation only")

# M = 8: the list used in C2Small.lean
P8 = [0, 1, 3, 7, 4, 2, 6, 5]
assert check(8, [(P8[(i + 1) % 8] - P8[i]) % 8 for i in range(8)])
print("M = 8: list", P8, "ok")
