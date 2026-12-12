#!/usr/bin/env python3
"""The example with all residues odd: the spectral condition (1) of Section 4.4 is needed.

Statement tested.  Part II uses the residues s_0, ..., s_{64m-1} only through the
spectral condition (1) of Section 4.4.  This program checks by brute force that
without (1) the conclusion of Core fails already with K = 4 colours: if every
residue is odd, then for n = 2^m the ranking

    Y(x) = x        for even x,
    Y(x) = n - x    for odd x          (x in {0, ..., n-1})

and the colourings C_i(x) = (x mod 2, [x <= s_i]) (four colours, comparison of
representatives) satisfy the four constraints of Section 1 (Part I).  No adjustment
of Y is needed: n - x is odd and lies in {1, ..., n-1} when x is odd, so Y maps the
even points to themselves and permutes the odd points; it is a bijection onto
{0, ..., n-1}.

How.  For m = 1, ..., 12 and every odd residue s (each residue gets its own
colouring, so it suffices to check one residue at a time), constraints 2 and 3 are
checked exhaustively: on each colour class, sorted by Y, the values Y(s - x) must be
increasing (this is equivalent to constraint 2), and C(s - x) must be one colour
per class (constraint 3).  For m <= 7 constraint 2 is also checked over all pairs
(x, x') directly.  Constraint 1 is checked directly and constraint 4 by counting the
pairs (X_j, Y_j) for every j.  The program also prints the quantity
max_k |E_i exp(2 pi i k s_i / n)|, which is 1 (at k = n/2) for odd residues, so (1)
fails, and, for m = 6 and one list of 64m random odd residues, the largest ratio
||J_A f||^2 / (4 E_i ||J_(A,D_i) f - J_A f||^2) over all scales a and frequencies
r with a < r < m: a ratio above 1 means that the inequality of Proposition 7.3,
which assumes (1), fails for this instance.

Run: python3 odd_residues_example.py      (standard library and numpy; running times in output/timings.txt)
"""
import itertools
import math
import numpy as np


def ranking(n):
    x = np.arange(n)
    return np.where(x % 2 == 0, x, (n - x) % n)


def colouring(n, s):
    x = np.arange(n)
    return (x % 2) * 2 + (x <= s).astype(int)  # four colours


def check(m, s, Y, brute):
    n = 2 ** m
    x = np.arange(n)
    R = (s - x) % n
    C = colouring(n, s)
    ok2 = ok3 = True
    for c in np.unique(C):
        cls = x[C == c]
        cls = cls[np.argsort(Y[cls])]
        if np.any(np.diff(Y[R[cls]]) <= 0):
            ok2 = False
        if len(np.unique(C[R[cls]])) != 1:
            ok3 = False
    if brute:
        for a, b in itertools.combinations(range(n), 2):
            if C[a] == C[b]:
                lo, hi = (a, b) if Y[a] < Y[b] else (b, a)
                if not Y[R[lo]] < Y[R[hi]]:
                    ok2 = False
    return ok2, ok3


def support_sizes(m, Y):
    n = 2 ** m
    x = np.arange(n)
    return [len(set(zip((x >> (m - j)).tolist(), (Y >> (m - j)).tolist()))) for j in range(m + 1)]


def Phi(t):
    t = np.asarray(t, float)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = t[nz] * np.log(np.abs(t[nz]))
    return out


def kappa(k):
    return (Phi(k + 1) - 2 * Phi(k) + Phi(k - 1)) / math.pi


def J(labels, Y, g):
    """J_W g for the labelling W given as an integer array `labels` (Section 5.5)."""
    out = np.zeros_like(g, dtype=complex)
    for lab in np.unique(labels):
        cls = np.where(labels == lab)[0]
        cls = cls[np.argsort(Y[cls])]          # the list, ordered by Y
        pos = np.arange(len(cls))
        Kmat = kappa(pos[:, None] - pos[None, :])
        out[cls] = Kmat @ g[cls]
    return out


def main():
    print("Example with all residues odd: Y(x) = x (x even), n - x (x odd); C_s(x) = (x mod 2, [x <= s])")
    print("Number of colours K = 4; constraint 4 allows at most 2K*2^j = 8*2^j pairs at level j.\n")
    allok = True
    for m in range(1, 13):
        n = 2 ** m
        Y = ranking(n)
        c1 = sorted(Y.tolist()) == list(range(n))
        odd = range(1, n, 2)
        res = [check(m, s, Y, brute=(m <= 7)) for s in odd]
        c2 = all(r[0] for r in res)
        c3 = all(r[1] for r in res)
        sup = support_sizes(m, Y)
        c4 = all(sup[j] <= 8 * 2 ** j for j in range(m + 1))
        maxratio = max(sup[j] / 2 ** j for j in range(m + 1))
        allok &= c1 and c2 and c3 and c4
        print(f"m={m:2d} n={n:5d} odd residues checked={len(odd):5d}  constraint1={c1} constraint2={c2} "
              f"constraint3={c3} constraint4={c4}  max_j #pairs/2^j = {maxratio:.2f}"
              + ("  (constraint 2 also checked over all pairs)" if m <= 7 else ""))
    print(f"\nAll four constraints hold for every odd residue, m = 1..12: {allok}")

    # the spectral condition (1) fails
    rng = np.random.default_rng(20261212)
    m = 6
    n = 2 ** m
    d = 64 * m
    S = 2 * rng.integers(0, n // 2, size=d) + 1
    k = np.arange(1, n)
    spec = np.abs(np.exp(2j * np.pi * np.outer(k, S) / n).mean(axis=1))
    print(f"\nm={m}, d=64m={d} random odd residues (seed 20261212): max_k |E_i exp(2 pi i k s_i/n)| = "
          f"{spec.max():.4f} at k = {int(k[np.argmax(spec)])}  (condition (1) asks for <= 1/2)")

    # Proposition 7.3 fails for this instance
    x = np.arange(n)
    Y = ranking(n)
    worst = (0.0, None)
    for a in range(0, m):
        A = x >> (m - a)
        for r in range(a + 1, m):
            f = np.exp(2j * np.pi * (2 ** r) * x / n)
            JA = J(A, Y, f)
            lhs = np.mean(np.abs(JA) ** 2)
            rhs = 0.0
            for s in S:
                R = (s - x) % n
                C = colouring(n, s)
                N = R >> (m - a)
                lab = (A * 4 + C) * (2 ** a) + N
                rhs += np.mean(np.abs(J(lab, Y, f) - JA) ** 2)
            rhs = 4 * rhs / d
            ratio = lhs / rhs if rhs > 0 else math.inf
            if ratio > worst[0]:
                worst = (ratio, (a, r, lhs, rhs))
    ratio, (a, r, lhs, rhs) = worst
    print(f"Proposition 7.3 for this instance (m={m}): largest ||J_A f||^2 / (4 E_i||J_(A,D_i) f - J_A f||^2) "
          f"= {ratio:.4f} at a={a}, r={r} (||J_A f||^2 = {lhs:.4f}, 4 E_i||...||^2 = {rhs:.4f})")
    print("A ratio above 1 shows that the inequality of Proposition 7.3 fails when (1) fails." if ratio > 1 else
          "No violation of the inequality of Proposition 7.3 was found for this instance.")


if __name__ == "__main__":
    main()
