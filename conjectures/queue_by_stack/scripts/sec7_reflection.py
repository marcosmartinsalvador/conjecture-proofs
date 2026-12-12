#!/usr/bin/env python3
"""Section 7 on built instances: Lemma 7.1, the conjugation identity, Lemma 7.2 and
Proposition 7.3 (the reflection inequality (R)).

Instances.  m = 6 (n = 64 points) and m = 7 (n = 128), d = 64m residues drawn at
random (fixed seed) until the spectral condition (1) holds.  For several rankings Y
(for m = 6: identity, reversal, bit reversal, random, block and local shuffles; for
m = 7, to keep the running time down: bit reversal, random, local shuffle) every residue s_i gets a
colouring C_i built greedily: the pairs {x, s_i - x} are split into chains along
which both Y(x) and Y(s_i - x) increase, the points x with Y(x) < Y(s_i - x) of
chain c get colour 2c+1, their images colour 2c+2, and fixed points colour 0.  This
satisfies constraints 2 and 3 of Section 1 (checked).  Section 7 allows any number
K of colours, and with K >= n constraint 4 holds trivially (also checked).

Tests.
  (a) Lemma 7.1: for every scale a and every i, R_i maps each list of (A, D_i) onto
      a list of (A, D_i), preserving the order of Y.
      Control: with (P, D_i), P = (X_a, Y_{a+1}), in place of (A, D_i) this fails in
      some cases (the remark after Proposition 7.3).
  (b) The identity Z_i(R_i x) = conj(Z_i(x)) of the proof of Proposition 7.3, with
      Z_i = conj(f) J_(A,D_i) f, and J_(A,D_i)(g o R_i) = (J_(A,D_i) g) o R_i
      (Proposition 5.4(4)) for a random g.
  (c) Lemma 7.2: the least value of E_i ||Z o R_i - conj Z||^2 / ||Z||^2 over all Z
      with Re E_x Z = 0, computed exactly as the least eigenvalue of a quadratic
      form; Lemma 7.2 says it is at least 1.  Controls: without the condition
      Re E_x Z = 0 the least value is 0, and for odd residues (which violate (1))
      it drops below 1.
  (d) Proposition 7.3: for every a and r with 0 <= a < r <= m-1, the ratio
      ||J_A f||^2 / (4 E_i ||J_(A,D_i) f - J_A f||^2), which must be at most 1.

Run: python3 sec7_reflection.py      (numpy; running times in output/timings.txt)
"""
import math
import numpy as np

rng = np.random.default_rng(7)


def Phi(t):
    t = np.asarray(t, float)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = t[nz] * np.log(np.abs(t[nz]))
    return out


KAPPA_CACHE = {}


def kappa_matrix(L):
    if L not in KAPPA_CACHE:
        p = np.arange(L)
        k = p[:, None] - p[None, :]
        KAPPA_CACHE[L] = (Phi(k + 1) - 2 * Phi(k) + Phi(k - 1)) / math.pi
    return KAPPA_CACHE[L]


def lists_of(labels, Y):
    """The lists of a labelling: its classes, each ordered by increasing Y."""
    order = np.lexsort((Y, labels))
    lab_sorted = labels[order]
    cuts = np.flatnonzero(np.diff(lab_sorted)) + 1
    return np.split(order, cuts)


def J(labels, Y, g):
    """J_W g (Section 5.5); g may be a matrix whose columns are functions."""
    out = np.zeros(g.shape, dtype=complex)
    for cls in lists_of(labels, Y):
        out[cls] = kappa_matrix(len(cls)) @ g[cls]
    return out


def rankings(m):
    n = 2 ** m
    x = np.arange(n)
    out = {'identity': x.copy(), 'reverse': n - 1 - x,
           'bitrev': np.array([int(format(v, f'0{m}b')[::-1], 2) for v in x]),
           'random': rng.permutation(n)}
    for c in (2, m // 2):
        blocks = rng.permutation(2 ** (m - c))
        out[f'blockshuffle{c}'] = (blocks[x >> c] << c) | (x & (2 ** c - 1))
    y = x.copy()
    for b in range(0, n, 8):
        y[b:b + 8] = b + rng.permutation(8)
    out['localshuffle3'] = y
    return out


def greedy_colouring(Y, R):
    n = len(Y)
    C = np.zeros(n, dtype=int)
    plus = sorted((x for x in range(n) if R[x] != x and Y[x] < Y[R[x]]), key=lambda x: Y[x])
    tails = []
    for x in plus:
        yv = Y[R[x]]
        for c, t in enumerate(tails):
            if t < yv:
                tails[c] = yv
                break
        else:
            tails.append(yv)
            c = len(tails) - 1
        C[x] = 2 * c + 1
        C[R[x]] = 2 * c + 2
    return C


def constraints_hold(m, S, Y, Cs, K):
    n = 2 ** m
    x = np.arange(n)
    ok = sorted(Y.tolist()) == list(range(n))
    for s, C in zip(S, Cs):
        R = (s - x) % n
        if C.max() >= K:
            ok = False
        for cls in lists_of(C, Y):
            if np.any(np.diff(Y[R[cls]]) <= 0):
                ok = False                      # constraint 2
            if len(np.unique(C[R[cls]])) != 1:
                ok = False                      # constraint 3
    for j in range(m + 1):
        if len(set(zip((x >> (m - j)).tolist(), (Y >> (m - j)).tolist()))) > 2 * K * 2 ** j:
            ok = False                          # constraint 4
    return ok


def maps_lists(labels, Y, R):
    """True iff R maps every list of `labels` onto a list, preserving the order of Y."""
    lists = lists_of(labels, Y)
    where = {}
    for k, cls in enumerate(lists):
        for z in cls:
            where[z] = k
    for cls in lists:
        img = R[cls]
        tgt = {where[z] for z in img}
        if len(tgt) != 1:
            return False
        if not np.array_equal(img, lists[tgt.pop()]):
            return False
    return True


def spectral(S, n):
    k = np.arange(1, n)
    return np.abs(np.exp(2j * np.pi * np.outer(k, S) / n).mean(axis=1)).max()


def lemma72_min(S, n, constrained=True):
    """min over Z (Re E Z = 0 if constrained) of E_i||Z o R_i - conj Z||^2 / ||Z||^2.
    Real coordinates Z = u + i v: Z o R - conj Z = (u o R - u) + i (v o R + v)."""
    Q = np.zeros((2 * n, 2 * n))
    x = np.arange(n)
    for s in S:
        P = np.zeros((n, n))
        P[x, (s - x) % n] = 1
        Au, Av = P - np.eye(n), P + np.eye(n)
        Q[:n, :n] += Au.T @ Au
        Q[n:, n:] += Av.T @ Av
    Q /= len(S)
    if not constrained:
        return np.linalg.eigvalsh(Q).min()
    basis = np.linalg.svd(np.ones((1, n)))[2][1:]        # mean-zero real part
    B = np.zeros((2 * n - 1, 2 * n))
    B[:n - 1, :n] = basis
    B[n - 1:, n:] = np.eye(n)
    return np.linalg.eigvalsh(B @ Q @ B.T).min()


def main():
    for m in (6, 7):
        n = 2 ** m
        d = 64 * m
        x = np.arange(n)
        tries = 0
        while True:
            tries += 1
            S = rng.integers(0, n, size=d)
            if spectral(S, n) <= 0.5:
                break
        print(f"=== m={m}, n={n}, d={d} residues; max_k |E_i exp(2 pi i k s_i/n)| = {spectral(S, n):.4f} "
              f"(condition (1): <= 1/2; draws needed: {tries})")
        lam = lemma72_min(S, n)
        lam_free = lemma72_min(S, n, constrained=False)
        Sodd = 2 * rng.integers(0, n // 2, size=d) + 1
        lam_odd = lemma72_min(Sodd, n)
        print(f"  Lemma 7.2: least E_i||Z o R_i - conj Z||^2/||Z||^2 with Re E Z = 0: {lam:.4f} (claim >= 1); "
              f"without Re E Z = 0: {abs(lam_free):.4f}; odd residues (spectral value {spectral(Sodd, n):.2f}): {lam_odd:.4f}")
        tot = {'l71': 0, 'l71_fail': 0, 'pd_fail': 0, 'pd_tests': 0, 'conj': 0.0, 'comm': 0.0}
        worst = (0.0, None)
        for name, Y in rankings(m).items():
            if m == 7 and name not in ('bitrev', 'random', 'localshuffle3'):
                continue
            Cs = [greedy_colouring(Y, (s - x) % n) for s in S]
            K = max(n, max(int(C.max()) + 1 for C in Cs))
            assert constraints_hold(m, S, Y, Cs, K), name
            ncol = max(int(C.max()) + 1 for C in Cs)
            g = rng.standard_normal(n) + 1j * rng.standard_normal(n)
            wr = 0.0
            for a in range(0, m):
                A = x >> (m - a)
                Yp = Y >> (m - a - 1)
                rs = list(range(a + 1, m))
                F = np.exp(2j * np.pi * np.outer(x, 2.0 ** np.array(rs)) / n) if rs else None
                JA = J(A, Y, F) if rs else None
                rhs = np.zeros(len(rs))
                for s, C in zip(S, Cs):
                    R = (s - x) % n
                    N = R >> (m - a)
                    lab = (C * 2 ** a + A) * 2 ** a + N
                    tot['l71'] += 1
                    if not maps_lists(lab, Y, R):
                        tot['l71_fail'] += 1
                    labP = lab * 2 ** (a + 1) + Yp
                    tot['pd_tests'] += 1
                    if not maps_lists(labP, Y, R):
                        tot['pd_fail'] += 1
                    tot['comm'] = max(tot['comm'], np.abs(J(lab, Y, g[R]) - J(lab, Y, g)[R]).max())
                    if rs:
                        JD = J(lab, Y, F)
                        Z = np.conj(F) * JD
                        tot['conj'] = max(tot['conj'], np.abs(Z[R] - np.conj(Z)).max())
                        rhs += np.mean(np.abs(JD - JA) ** 2, axis=0)
                for k, r in enumerate(rs):
                    lhs = np.mean(np.abs(JA[:, k]) ** 2)
                    rh = 4 * rhs[k] / d
                    ratio = lhs / rh if rh > 0 else (math.inf if lhs > 1e-15 else 0.0)
                    wr = max(wr, ratio)
                    if ratio > worst[0]:
                        worst = (ratio, (name, a, r, lhs, rh))
            print(f"  ranking {name:14s}: colours used {ncol:3d}; largest ratio in Proposition 7.3 over a<r: {wr:.4f}")
        print(f"  Lemma 7.1: (A,D_i) lists mapped onto lists in order: {tot['l71'] - tot['l71_fail']}/{tot['l71']} cases")
        print(f"  control, (P,D_i) with P=(X_a,Y_(a+1)) in place of (A,D_i): fails in {tot['pd_fail']}/{tot['pd_tests']} cases")
        print(f"  identity Z_i(R_i x) = conj Z_i(x): max deviation {tot['conj']:.1e}; "
              f"J(g o R_i) = (J g) o R_i: max deviation {tot['comm']:.1e}")
        ratio, (name, a, r, lhs, rhs) = worst
        print(f"  Proposition 7.3: largest ratio ||J_A f||^2 / (4 E_i||J_(A,D_i)f - J_A f||^2) = {ratio:.4f} "
              f"(ranking {name}, a={a}, r={r}; {lhs:.4f} vs {rhs:.4f}); claim <= 1: {ratio <= 1}")


if __name__ == "__main__":
    main()
