#!/usr/bin/env python3
"""Lemma (7) in Section 10: the derivative formula for G(t) = B(p(t); u, v), against finite
differences, and the elementary steps of the proof.

Notation of Sections 5.3 and 10: for a probability vector p and u, v in C^N,
B(p; u, v) = int conj(v_p) H u_p, where u_p, v_p are the step functions with values u_j,
v_j on consecutive cells of lengths p_j starting at 0.  By (5.2),
    B(p; u, v) = -(1/pi) sum_{k,l} conj(alpha_k) beta_l Phi(e_k - e_l),
with the edges e_k = p_0 + ... + p_(k-1) and the jumps alpha, beta of v, u.

Tests.
  (a) The jump form (5.2) of B against the cell form sum_{i,j} conj(v_i) K_ij u_j with
      K_ij = (1/pi) int_{I_i} int_{I_j} dz dx/(x - z) in closed form (two independent
      evaluations of the same pairing).
  (b) For p(t) = (1-t) p + t p', the formula of Section 10
          G'(t) = -(1/pi) sum_{k,l} conj(alpha_k) beta_l (theta_k - theta_l) ln|e_k(t) - e_l(t)|,
      theta_k = e_k(p') - e_k(p), against a five-point central finite difference of G
      computed in extended precision (numpy longdouble), on 60 random instances with
      N between 2 and 300 cells, including instances where p or p' has zero cells
      (cells that appear or disappear) and instances with jointly zero cells (deleted).
  (c) The same derivative written through Step 3 of Lemma 5.2 as
          G'(t) = T1 + T2 - (1/pi) Cald,
      T1 = int conj(v) b H u, T2 = int conj(v) H(b u), Cald the commutator term with the
      piecewise linear V of velocities theta, b = V' = (p'_j - p_j)/p_j(t) on cell j.  As a
      control, flipping the sign of the commutator term (T1 + T2 + (1/pi) Cald) must
      make the agreement fail.
  (d) The elementary inequality used after Lemma 5.2:
          sum_j (p'_j - p_j)^2 / p_j(t) <= ||p - p'||_1 / min(t, 1 - t),
      on random instances, and int_0^1 min(t, 1-t)^(-1/2) dt = 2 sqrt 2.

Run: python3 lemma7_derivative.py      (numpy and scipy; running times in output/timings.txt)
"""
import math
import warnings
import numpy as np
from scipy import integrate

warnings.filterwarnings("ignore", category=integrate.IntegrationWarning)
rng = np.random.default_rng(7)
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


def edges(p, dtype=np.float64):
    p = np.asarray(p, dtype=dtype)
    e = np.concatenate([np.zeros(1, dtype=dtype), np.cumsum(p)])
    return e


def B_jump(p, u, v, dtype=np.float64):
    """(5.2) in the given precision; cells of length zero are harmless in this form."""
    e = edges(p, dtype)
    P = Phi(e[:, None] - e[None, :])
    al, be = jumps(v), jumps(u)
    ar, ai = al.real.astype(dtype), al.imag.astype(dtype)
    br, bi = be.real.astype(dtype), be.imag.astype(dtype)
    re = ar @ P @ br + ai @ P @ bi
    im = ar @ P @ bi - ai @ P @ br
    return -(re + 1j * im) / dtype(PI) if dtype is not np.float64 else -(re + 1j * im) / PI


def K_cells(e):
    a, b = e[:-1], e[1:]
    K = (Phi(b[:, None] - a[None, :]) - Phi(a[:, None] - a[None, :])
         - Phi(b[:, None] - b[None, :]) + Phi(a[:, None] - b[None, :])) / PI
    np.fill_diagonal(K, 0.0)
    return K


def cald_matrix(e, theta):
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


def Gprime_formula(p, q, t, u, v):
    e = edges((1 - t) * p + t * q)
    th = edges(q) - edges(p)
    al, be = jumps(v), jumps(u)
    M = (th[:, None] - th[None, :]) * logabs(e[:, None] - e[None, :])
    return -(np.conj(al) @ M @ be) / PI


def Gprime_fd(p, q, t, u, v, h=1e-5):
    LD = np.longdouble
    G = lambda s: B_jump((1 - LD(s)) * p.astype(LD) + LD(s) * q.astype(LD), u, v, LD)
    return (-G(t + 2 * h) + 8 * G(t + h) - 8 * G(t - h) + G(t - 2 * h)) / (12 * h)


def decomposition(p, q, t, u, v):
    keep = (p > 0) | (q > 0)
    p, q, u, v = p[keep], q[keep], u[keep], v[keep]
    w = (1 - t) * p + t * q
    e = edges(w)
    theta = edges(q) - edges(p)
    b = (q - p) / w
    K = K_cells(e)
    T1 = np.conj(v) @ (b * (K @ u))
    T2 = np.conj(v) @ (K @ (b * u))
    Cald = np.conj(v) @ (cald_matrix(e, theta) @ u)
    return T1, T2, Cald


def main():
    print("(a) B by the jump form (5.2) against the cell form")
    worst = 0.0
    for N in (1, 3, 10, 100, 500):
        p = rng.dirichlet(np.ones(N) * 0.7)
        u = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        v = rng.standard_normal(N) + 1j * rng.standard_normal(N)
        Bc = np.conj(v) @ (K_cells(edges(p)) @ u)
        worst = max(worst, abs(B_jump(p, u, v) - Bc))
    print(f"  N = 1, 3, 10, 100, 500: max |jump form - cell form| = {worst:.1e}")

    print("(b), (c) derivative of G(t) = B(p(t); u, v): formula of Section 10, Step 3 decomposition, "
          "and the decomposition with the commutator sign flipped, against finite differences")
    worst_f = worst_d = 0.0
    best_flip = math.inf
    shown = 0
    for trial in range(60):
        N = int(rng.choice([2, 3, 5, 10, 30, 100, 300]))
        p = rng.dirichlet(np.ones(N) * rng.choice([0.5, 1, 10]))
        q = rng.dirichlet(np.ones(N) * rng.choice([0.5, 1, 10]))
        kind = trial % 4
        if kind == 1 and N > 2:      # p' deletes some cells (a sublist missing some classes)
            q = p.copy()
            q[rng.choice(N, max(1, N // 3), replace=False)] = 0
            q /= q.sum()
        if kind == 2 and N > 2:      # p has zero cells that appear in p'
            p = q.copy()
            p[rng.choice(N, max(1, N // 3), replace=False)] = 0
            p /= p.sum()
        if kind == 3 and N > 3:      # jointly zero cells
            z = rng.choice(N, max(1, N // 4), replace=False)
            p[z] = 0
            q[z] = 0
            p /= p.sum()
            q /= q.sum()
        u = np.exp(2j * PI * rng.random(N)) * rng.random(N) ** 0.3
        v = np.exp(2j * PI * rng.random(N))
        t = float(rng.uniform(0.05, 0.95))
        fd = complex(Gprime_fd(p, q, t, u, v))
        fo = Gprime_formula(p, q, t, u, v)
        T1, T2, Cald = decomposition(p, q, t, u, v)
        dec = T1 + T2 - Cald / PI
        flip = T1 + T2 + Cald / PI
        scale = max(abs(fd), 1e-12)
        worst_f = max(worst_f, abs(fo - fd) / scale)
        worst_d = max(worst_d, abs(dec - fd) / scale)
        best_flip = min(best_flip, abs(flip - fd) / scale)
        if shown < 8:
            shown += 1
            print(f"  N={N:4d} t={t:.3f}: finite difference {fd:.10f}  formula {fo:.10f}  "
                  f"T1+T2-Cald/pi {dec:.10f}  sign flipped {flip:.4f}")
    print(f"  60 instances: max relative error, formula of Section 10: {worst_f:.1e}; "
          f"T1+T2-Cald/pi: {worst_d:.1e}")
    print(f"  control, commutator sign flipped: smallest relative error over the 60 instances {best_flip:.2e} "
          f"(the flipped formula fails in every instance: {best_flip > 1e-3})")

    print("(d) elementary steps of the proof of Lemma (7)")
    worst = 0.0
    for trial in range(20000):
        N = int(rng.integers(1, 50))
        p = rng.dirichlet(np.ones(N) * rng.choice([0.1, 1, 10]))
        q = rng.dirichlet(np.ones(N) * rng.choice([0.1, 1, 10]))
        t = float(rng.uniform(1e-4, 1 - 1e-4))
        w = (1 - t) * p + t * q
        keep = w > 0
        lhs = np.sum((q[keep] - p[keep]) ** 2 / w[keep])
        rhs = np.abs(p - q).sum() / min(t, 1 - t)
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    val, _ = integrate.quad(lambda s: min(s, 1 - s) ** -0.5, 0, 1, points=[0.5])
    print(f"  20000 random instances: largest sum_j (p'_j-p_j)^2/p_j(t) divided by ||p-p'||_1/min(t,1-t): {worst:.4f} (claim <= 1)")
    print(f"  int_0^1 min(t,1-t)^(-1/2) dt = {val:.12f}, 2 sqrt 2 = {2 * math.sqrt(2):.12f}")


if __name__ == "__main__":
    main()
