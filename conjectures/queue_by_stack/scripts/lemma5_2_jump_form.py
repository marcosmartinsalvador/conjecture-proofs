#!/usr/bin/env python3
"""Lemma 5.2 (Calderon's estimate in jump form): the identity of its proof and a search
for the largest ratio of the two sides.

For step functions g, h on edges e_0 < ... < e_N (values u_j, v_j, jumps beta_k,
alpha_k, cell lengths l_j) and real theta_0, ..., theta_N, Lemma 5.2 states
    |Lambda| <= C_J ||h||_4 ||g||_4 ||b||_2,
    Lambda = sum_{k,l} conj(alpha_k) beta_l (theta_k - theta_l) ln|e_k - e_l|,
    ||b||_2^2 = sum_j (theta_(j+1) - theta_j)^2 / l_j,
with C_J = C_M + 2 pi A_4, where C_M and A_4 are the constants of the classical
theorems C3 and C2 (Section 5.2), whose values the text does not fix.

Tests.
  (i)  Step 3 of the proof: Lambda = Cald - pi (T1 + T2), where
       T1 = int conj(h) b Hg, T2 = int conj(h) H(bg), and Cald is the double integral
       int conj(h(x)) pv int (V(x) - V(y))/(x - y)^2 g(y) dy dx with V the piecewise
       linear function with V(e_k) = theta_k.  The entries of Cald between two cells
       are computed in closed form and checked against two-dimensional adaptive
       quadrature (scipy.integrate.dblquad); T1 and T2 use the cell pairing of (5.2).
       The random instances use cells of length at least 1e-6 (total length 1): with
       much smaller cells the closed form of Cald loses accuracy in float64 through
       cancellation (on such instances a recomputation in extended precision reduces
       the discrepancy by a factor of about 1000, so it is rounding).
  (ii) The ratio Q = |Lambda| / (||h||_4 ||g||_4 ||b||_2) is maximised over g, h and
       theta for fixed cells by alternating exact best responses (for g and h the
       equality case of Hoelder's inequality, for theta a 2x2 eigenvalue problem),
       from several random starts, for families of partitions of [0,1] into N cells:
       equal cells, Dirichlet(0.3) cells, cells with lengths spread over six orders
       of magnitude, two-sided geometric grids (cells shrinking towards a point, scale
       ratio up to about 1e7), and Cantor-like multiscale cells; N up to 1024.  The
       best value for each N is re-evaluated in extended precision (numpy longdouble).

A numerical maximisation only gives lower bounds for the supremum; the output shows
the largest ratio found and how it grows with N.  For comparison: any admissible A_4
is at least cot(pi/8) (Pichorides), so C_J >= 2 pi cot(pi/8), which is about 15.2.

Run: python3 lemma5_2_jump_form.py      (numpy and scipy; running times in output/timings.txt)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
import math
import time
import warnings
import numpy as np
from scipy import integrate

warnings.filterwarnings("ignore", category=integrate.IntegrationWarning)
rng = np.random.default_rng(52)
PI = math.pi


def Phi(t):
    t = np.asarray(t)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = t[nz] * np.log(np.abs(t[nz]))
    return out


def logabs(t):
    t = np.asarray(t)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = np.log(np.abs(t[nz]))
    return out


def jumps(u):
    z = np.zeros(1, dtype=complex)
    return np.diff(np.concatenate([z, np.asarray(u, complex), z]))


def Lambda(e, u, v, theta):
    al, be = jumps(v), jumps(u)
    M = logabs(e[:, None] - e[None, :])
    return np.conj(al) @ ((theta[:, None] - theta[None, :]) * M) @ be


def cell_pairing_matrix(e):
    """K[i, j] = (1/pi) int_{I_i} int_{I_j} dz dx / (x - z) (principal value)."""
    a, b = e[:-1], e[1:]
    K = (Phi(b[:, None] - a[None, :]) - Phi(a[:, None] - a[None, :])
         - Phi(b[:, None] - b[None, :]) + Phi(a[:, None] - b[None, :])) / PI
    np.fill_diagonal(K, 0.0)
    return K


def cald_matrix(e, theta):
    """C[i, j] = int_{I_i} int_{I_j} (V(x) - V(y))/(x - y)^2 dy dx for i != j, V piecewise linear.
    On I_i, V(x) = A_i + s_i x; a primitive in (x, y) of the integrand is
    G(x, y) = (A_i - A_j + s_i y - s_j x) ln|x - y|, which vanishes at a touching corner."""
    a, b = e[:-1], e[1:]
    s = np.diff(theta) / np.diff(e)
    A = theta[:-1] - s * a
    N = len(a)
    C = np.zeros((N, N))
    for xs, ys, sg in ((b, b, 1), (a, b, -1), (b, a, -1), (a, a, 1)):
        X = xs[:, None]
        Yv = ys[None, :]
        C += sg * (A[:, None] - A[None, :] + s[:, None] * Yv - s[None, :] * X) * logabs(X - Yv)
    np.fill_diagonal(C, 0.0)
    return C


def check_identity():
    print("(i) Step 3 of the proof: Lambda = Cald - pi (T1 + T2)")
    # closed form of Cald entries against 2D quadrature
    e = np.array([0.0, 0.15, 0.4, 0.5, 0.7, 1.0])
    theta = rng.standard_normal(6)
    C = cald_matrix(e, theta)
    s = np.diff(theta) / np.diff(e)

    def V(x):
        i = min(np.searchsorted(e, x, side='right') - 1, 4)
        return theta[i] + s[i] * (x - e[i])
    worst = 0.0
    for (i, j) in [(0, 2), (3, 1), (0, 1), (2, 3), (4, 3), (1, 4)]:
        q, _ = integrate.dblquad(lambda y, x: (V(x) - V(y)) / (x - y) ** 2, e[i], e[i + 1], e[j], e[j + 1],
                                 epsabs=1e-12, epsrel=1e-11)
        worst = max(worst, abs(q - C[i, j]))
        print(f"  Cald entry ({i},{j}){' (adjacent cells)' if abs(i - j) == 1 else ''}: closed {C[i, j]: .10f}  quadrature {q: .10f}")
    print(f"  max |closed - quadrature| = {worst:.1e}")
    worst = 0.0
    for trial in range(200):
        N = int(rng.integers(1, 60))
        while True:
            ell = rng.dirichlet(np.ones(N) * rng.choice([0.5, 1, 5]))
            if ell.min() >= 1e-6:
                break
        e = np.concatenate([[0.0], np.cumsum(ell)])
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        v = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        theta = rng.standard_normal(N + 1)
        sig = np.diff(theta) / ell
        K = cell_pairing_matrix(e)
        T1 = np.conj(v) @ (sig * (K @ u))
        T2 = np.conj(v) @ (K @ (sig * u))
        Cald = np.conj(v) @ (cald_matrix(e, theta) @ u)
        lam = Lambda(e, u, v, theta)
        worst = max(worst, abs(lam - (Cald - PI * (T1 + T2))) / max(1.0, abs(lam)))
    print(f"  200 random instances (N = 1..59, all cells >= 1e-6): max relative |Lambda - (Cald - pi(T1+T2))| = {worst:.1e}")


def maximise_Q(e, iters=200, restarts=3):
    ell = np.diff(e)
    N = len(ell)
    M = logabs(e[:, None] - e[None, :])

    def D(u):
        return jumps(u)

    def DT(y):      # adjoint of the jump map: (D^T y)_j = y_j - y_(j+1)
        return y[:-1] - y[1:]

    def n4(x):
        return (np.sum(np.abs(x) ** 4 * ell)) ** 0.25

    best = (0.0, None)
    for r in range(restarts):
        u = np.exp(2j * PI * rng.random(N))
        v = np.exp(2j * PI * rng.random(N))
        theta = np.concatenate([[0.0], np.cumsum(rng.standard_normal(N) * ell)])
        last = 0.0
        for it in range(iters):
            Mth = theta[:, None] * M - M * theta[None, :]
            y = DT(Mth @ D(u))                      # Lambda = conj(v) . y
            v = np.exp(1j * np.angle(y)) * np.abs(y / ell) ** (1 / 3)
            v = v / n4(v)
            w = DT(Mth.T @ np.conj(D(v)))           # Lambda = w . u
            u = np.exp(-1j * np.angle(w)) * np.abs(w / ell) ** (1 / 3)
            u = u / n4(u)
            al, be = D(v), D(u)
            c = np.conj(al) * (M @ be) - be * (M @ np.conj(al))   # Lambda = sum theta_k c_k
            dj = np.cumsum(c[::-1])[::-1][1:]                     # d_j = sum_{k>j} c_k
            P = np.stack([dj.real, dj.imag])
            G = (P * ell) @ P.T
            evals, evecs = np.linalg.eigh(G)
            cphi, sphi = evecs[:, -1]
            sig = cphi * dj.real + sphi * dj.imag                 # optimal slopes, up to scale
            sig = sig / math.sqrt(np.sum(sig ** 2 * ell))
            theta = np.concatenate([[0.0], np.cumsum(sig * ell)])
            lam = Lambda(e, u, v, theta)
            nb = math.sqrt(np.sum(sig ** 2 * ell))
            Q = abs(lam) / (n4(u) * n4(v) * nb)
            if Q < last * (1 + 1e-10):
                break
            last = Q
        if last > best[0]:
            best = (last, (u, v, theta))
    return best


def Q_longdouble(e, u, v, theta):
    LD = np.longdouble
    e = e.astype(LD)
    theta = theta.astype(LD)
    ell = np.diff(e)
    al, be = jumps(v), jumps(u)
    d = e[:, None] - e[None, :]
    M = np.zeros_like(d)
    nz = d != 0
    M[nz] = np.log(np.abs(d[nz]))
    W = (theta[:, None] - theta[None, :]) * M
    ar, ai = al.real.astype(LD), al.imag.astype(LD)
    br, bi = be.real.astype(LD), be.imag.astype(LD)
    re = ar @ W @ br + ai @ W @ bi
    im = ar @ W @ bi - ai @ W @ br
    lam = np.sqrt(re * re + im * im)
    n4 = lambda x: (np.sum(np.abs(x).astype(LD) ** 4 * ell)) ** LD(0.25)
    nb = np.sqrt(np.sum(np.diff(theta) ** 2 / ell))
    return float(lam / (n4(u) * n4(v) * nb))


def partitions(N):
    out = {'equal': np.ones(N) / N,
           'dirichlet0.3': rng.dirichlet(np.ones(N) * 0.3)}
    w = 10 ** rng.uniform(-6, 0, N)
    out['six_decades'] = w / w.sum()
    half = N // 2
    ratio = (1e7) ** (1 / max(1, half - 1))
    sizes = ratio ** (-np.arange(half, dtype=float))
    w = np.concatenate([sizes, sizes[::-1]])
    out['geometric_two_sided'] = w / w.sum()
    t = 0.3
    segs = [1.0]
    while len(segs) * 3 <= N:
        segs = [x * f for x in segs for f in (t, 1 - 2 * t, t)]
    segs = segs + [segs[-1] * 1e-3] * (N - len(segs))
    w = np.array(segs)
    out['cantor'] = w / w.sum()
    return out


def main():
    check_identity()
    print("\n(ii) largest ratio Q = |Lambda| / (||h||_4 ||g||_4 ||b||_2) found")
    t0 = time.time()
    overall = 0.0
    for N in (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        row = []
        bestN = (0.0, None, None)
        for name, ell in partitions(N).items():
            e = np.concatenate([[0.0], np.cumsum(ell)])
            e[-1] = 1.0
            if np.any(np.diff(e) <= 0):
                continue
            Q, data = maximise_Q(e, restarts=3 if N <= 256 else 1, iters=200 if N <= 256 else 80)
            row.append(f"{name} {Q:.4f}")
            if Q > bestN[0]:
                bestN = (Q, e, data)
        Q, e, (u, v, theta) = bestN
        Qld = Q_longdouble(e, u, v, theta)
        overall = max(overall, Q)
        print(f"  N={N:5d}: " + ", ".join(row) + f" | best {Q:.4f} (extended precision {Qld:.4f})  [{time.time() - t0:.0f}s]",
              flush=True)
    print(f"Largest ratio found: {overall:.4f}; for comparison 2 pi cot(pi/8) = {2 * PI / math.tan(PI / 8):.4f} <= C_J.")


if __name__ == "__main__":
    main()
