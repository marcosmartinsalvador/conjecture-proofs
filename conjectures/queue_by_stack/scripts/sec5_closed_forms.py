#!/usr/bin/env python3
"""Section 5: the closed formulas for the Hilbert transform of a step function and for
the pairing, Lemma 5.3 (J_W is the unit-cell average of H) and parts of Proposition 5.4.

Tests.
  (5.1)  Hg(x) = (1/pi) sum_k beta_k ln|x - e_k| for random complex step functions g,
         against the principal value (1/pi) pv int g(z)/(x - z) dz computed by adaptive
         quadrature with a Cauchy weight (scipy.integrate.quad, weight='cauchy') on the
         cell containing x and plain quadrature on the other cells.
  (5.2)  int conj(h) Hg = -(1/pi) sum_{k,l} conj(alpha_k) beta_l Phi(e_k - e_l), against
         a nested numerical integral (outer adaptive quadrature over each cell of the
         numerical principal value above); plus the two consequences stated in
         Lemma 5.1: skew symmetry int conj(h) Hg = -int conj(Hh) g, and multiplication
         of the pairing by lambda when all edges are multiplied by lambda.
  5.3    kappa(i - j) = int_i^(i+1) H 1_[j,j+1) for |i - j| <= 6, against quadrature of the
         numerical principal value; and J_W g = unit-cell average of H applied to the
         step function of g on each list, for a random labelling W of 32 points.
  5.4    (1) ||J_W|| <= 1: largest singular value of the matrix (kappa(i - j))_{i,j<L}
         for L up to 2048; (3) skew symmetry and realness of that matrix;
         (5) <h, J_W g> = (1/n) sum over lists of the pairing (5.2) of the step functions.

Run: python3 sec5_closed_forms.py      (numpy and scipy; running times in output/timings.txt)
"""
import math
import warnings
import numpy as np
from scipy import integrate

# quadrature near the logarithmic singularities at the edges sometimes triggers
# IntegrationWarning; the agreement printed below is the test.
warnings.filterwarnings("ignore", category=integrate.IntegrationWarning)

rng = np.random.default_rng(5)
PI = math.pi


def Phi(t):
    t = np.asarray(t, float)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = t[nz] * np.log(np.abs(t[nz]))
    return out


def jumps(u):
    z = np.zeros(1, dtype=complex)
    return np.diff(np.concatenate([z, np.asarray(u, complex), z]))


def H_closed(e, u, x):
    beta = jumps(u)
    return (beta * np.log(np.abs(x - e))).sum() / PI


def H_numeric(e, u, x):
    """(1/pi) pv int g(z)/(x - z) dz by quadrature; g = sum u_j 1_[e_j, e_j+1)."""
    total = 0j
    for j in range(len(u)):
        c, d = e[j], e[j + 1]
        if c < x < d:
            # quad(weight='cauchy') returns pv int f(z)/(z - x) dz
            v, _ = integrate.quad(lambda z: 1.0, c, d, weight='cauchy', wvar=x)
            total += -u[j] * v
        else:
            v, _ = integrate.quad(lambda z: 1.0 / (x - z), c, d, limit=200)
            total += u[j] * v
    return total / PI


def pairing_closed(e, u, v):
    al, be = jumps(v), jumps(u)
    return -(np.conj(al) @ (Phi(e[:, None] - e[None, :]) @ be)) / PI


def pairing_numeric(e, u, v):
    tot = 0j
    for i in range(len(v)):
        re, _ = integrate.quad(lambda x: H_numeric(e, u, x).real, e[i], e[i + 1], limit=200)
        im, _ = integrate.quad(lambda x: H_numeric(e, u, x).imag, e[i], e[i + 1], limit=200)
        tot += np.conj(v[i]) * (re + 1j * im)
    return tot


def kappa(k):
    k = np.asarray(k, float)
    return (Phi(k + 1) - 2 * Phi(k) + Phi(k - 1)) / PI


def main():
    print("(5.1) closed formula for Hg against numerical principal value")
    worst = 0.0
    for trial in range(6):
        N = int(rng.integers(2, 7))
        e = np.sort(rng.uniform(-2, 3, N + 1))
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        for x in rng.uniform(-4, 5, 8):
            if np.min(np.abs(x - e)) < 1e-6:
                continue
            a, b = H_closed(e, u, x), H_numeric(e, u, x)
            worst = max(worst, abs(a - b))
    print(f"  6 step functions, 48 points: max |closed - numerical| = {worst:.1e}")

    print("(5.2) pairing in closed form against nested numerical integration")
    worst = 0.0
    for trial in range(4):
        N = int(rng.integers(2, 5))
        e = np.sort(rng.uniform(-1, 2, N + 1))
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        v = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        a, b = pairing_closed(e, u, v), pairing_numeric(e, u, v)
        worst = max(worst, abs(a - b))
        print(f"  N={N}: closed {a:.10f}  numerical {b:.10f}")
    print(f"  max |closed - numerical| = {worst:.1e}")
    worst_skew = worst_dil = 0.0
    for trial in range(200):
        N = int(rng.integers(1, 40))
        e = np.sort(rng.uniform(-5, 5, N + 1))
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        v = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        P = pairing_closed(e, u, v)
        Q = pairing_closed(e, v, u)          # int conj(u) H v
        worst_skew = max(worst_skew, abs(P + np.conj(Q)))
        lam = float(np.exp(rng.uniform(-3, 3)))
        worst_dil = max(worst_dil, abs(pairing_closed(lam * e, u, v) - lam * P) / max(1, abs(lam * P)))
    print(f"  skew symmetry, 200 random cases: max |int conj(h)Hg + conj(int conj(g)Hh)| = {worst_skew:.1e}")
    print(f"  dilation by lambda in [e^-3, e^3], 200 cases: max relative deviation = {worst_dil:.1e}")

    print("Lemma 5.3: kappa(i - j) against int_i^(i+1) H 1_[j,j+1)")
    worst = 0.0
    e1 = np.array([0.0, 1.0])
    for k in range(-6, 7):
        re, _ = integrate.quad(lambda t: H_numeric(e1, np.array([1.0]), t).real, k, k + 1, limit=200)
        worst = max(worst, abs(re - kappa(k)))
    print(f"  k = -6..6: max |kappa(k) - integral| = {worst:.1e};  kappa(1) = {kappa(1):.6f}, kappa(0) = {kappa(0):.1f}")

    # J_W = unit average of H on each list, for a random labelling
    n = 32
    Y = rng.permutation(n)
    W = rng.integers(0, 4, size=n)
    g = rng.standard_normal(n) + 1j * rng.standard_normal(n)
    h = rng.standard_normal(n) + 1j * rng.standard_normal(n)
    Jg_def = np.zeros(n, complex)
    Jg_num = np.zeros(n, complex)
    pair_lines = 0j
    for w in np.unique(W):
        lst = np.where(W == w)[0]
        lst = lst[np.argsort(Y[lst])]
        L = len(lst)
        pos = np.arange(L)
        Jg_def[lst] = kappa(pos[:, None] - pos[None, :]) @ g[lst]
        e = np.arange(L + 1, dtype=float)
        for i, xpt in enumerate(lst):
            re, _ = integrate.quad(lambda t: H_closed(e, g[lst], t).real, i, i + 1, limit=200, points=[i, i + 1])
            im, _ = integrate.quad(lambda t: H_closed(e, g[lst], t).imag, i, i + 1, limit=200, points=[i, i + 1])
            Jg_num[xpt] = re + 1j * im
        pair_lines += pairing_closed(e, g[lst], h[lst])
    print(f"  random labelling of {n} points (4 labels): max |J_W g (definition) - unit average of H| = "
          f"{np.abs(Jg_def - Jg_num).max():.1e}")
    lhs = np.mean(np.conj(h) * Jg_def)
    print(f"  Proposition 5.4(5): <h, J_W g> = {lhs:.10f}, (1/n) sum of pairings (5.2) = {pair_lines / n:.10f}")

    print("Proposition 5.4(1),(3): the matrix (kappa(i-j)), i,j < L")
    for L in (2, 8, 64, 512, 2048):
        p = np.arange(L)
        M = kappa(p[:, None] - p[None, :])
        sv = np.linalg.norm(M, 2)
        print(f"  L={L:5d}: largest singular value {sv:.6f} (claim <= 1);  max|M + M^T| = {np.abs(M + M.T).max():.1e}")


if __name__ == "__main__":
    main()
