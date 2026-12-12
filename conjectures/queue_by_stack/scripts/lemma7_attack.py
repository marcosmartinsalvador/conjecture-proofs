#!/usr/bin/env python3
"""Lemma (7) in Section 10: a search for pairs of partitions that make the ratio
    R = sup_{|u_j|,|v_j| <= 1} |B(p; u, v) - B(p'; u, v)| / ||p - p'||_1^(1/2)
large.  Lemma (7) says R <= C_7 = 2 sqrt2 C_J / pi for all N; the text does not fix
the value of C_J (Section 5.2), so a computation can only show how large R gets on the
families tried and whether it keeps growing with the number N of cells.

How.  For fixed (p, p') the supremum over u, v is the supremum of |conj(v)^T (K(p) - K(p')) u|
over unimodular vectors, where K(p)_ij = (1/pi) int_{I_i} int_{I_j} dz dx/(x - z) is the
cell form of the pairing (5.2) (cells of length zero give zero rows and columns).
It is computed by alternating maximisation (v = phase of Mu, u = phase of M^* v),
from random starts and from structured starts (characters, a chirp, +-1 patterns).
This gives a lower bound for the supremum.

Families of pairs (p, p'), N = 2, 4, ..., 512 cells (earlier runs of this kind went
to 3072 cells; here the sizes are kept to N <= 512, and N <= 1024 for the family
first_cell, so that the program runs in about three minutes):
  dirichlet_indep    two independent Dirichlet vectors (parameters 0.05 to 10);
  small_perturb      p' = (1-s) p + s q with s between 1e-6 and 1e-1;
  sparse_delete      p' = p with a random set of cells deleted (renormalised);
  periodic_delete    in a window of equal cells, every per-th cell deleted;
  adjacent_moves     mass moved between neighbouring cells;
  tiny_cells         big cells separated by tiny cells, the tiny ones shrunk or deleted;
  geometric          geometric cell lengths, with deletions or perturbations;
  cantor             Cantor-like multiscale lengths, with pieces shrunk or perturbed;
  alternate          equal cells against lengths (1 +- s)/N alternating;
  sublist            the situation of Proposition (9): a list of points cut into N
                     classes (intervals) of random sizes, each point coloured with a
                     class-dependent bias; p = class proportions in the list, p' = class
                     proportions in the sublist of one colour;
  first_cell         equal cells and p' with delta/2 more mass in the first cell
                     (delta = 0.002 and 0.02), N = 128 to 1024.
Pairs with ||p - p'||_1 < 1e-9 are skipped (float64 is not reliable there).  The best
pair for each N is re-evaluated with the jump form (5.2) in extended precision.

Run: python3 lemma7_attack.py      (numpy; running times in output/timings.txt)
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")
import math
import time
import numpy as np

rng = np.random.default_rng(12345)
PI = math.pi


def Phi(t):
    t = np.asarray(t)
    out = np.zeros_like(t)
    nz = t != 0
    out[nz] = t[nz] * np.log(np.abs(t[nz]))
    return out


def Kmat(p):
    e = np.concatenate([[0.0], np.cumsum(p)])
    a, b = e[:-1], e[1:]
    return (Phi(b[:, None] - a[None, :]) - Phi(a[:, None] - a[None, :])
            - Phi(b[:, None] - b[None, :]) + Phi(a[:, None] - b[None, :])) / PI


def B_jump_ld(p, u, v):
    LD = np.longdouble
    e = np.concatenate([np.zeros(1, LD), np.cumsum(np.asarray(p, LD))])
    P = Phi(e[:, None] - e[None, :])
    z = np.zeros(1, complex)
    al = np.diff(np.concatenate([z, v, z]))
    be = np.diff(np.concatenate([z, u, z]))
    ar, ai, br, bi = (x.astype(LD) for x in (al.real, al.imag, be.real, be.imag))
    re = ar @ P @ br + ai @ P @ bi
    im = ar @ P @ bi - ai @ P @ br
    return -(re + 1j * im) / LD(PI)


def norm(p):
    p = np.maximum(np.asarray(p, float), 0)
    return p / p.sum()


def alt_max(Kd, u0, iters=300):
    u = u0.astype(complex)
    last = -1.0
    for _ in range(iters):
        v = np.exp(1j * np.angle(Kd @ u))
        u = np.exp(1j * np.angle(Kd.conj().T @ v))
        val = abs(np.conj(v) @ (Kd @ u))
        if val <= last * (1 + 1e-12):
            break
        last = val
    return val, u, v


def starts(N, nrand):
    j = np.arange(N)
    S = [np.exp(2j * PI * k * (j + 0.5) / N) for k in sorted({1, 3, max(1, N // 4)})]
    S.append(np.exp(1j * PI * j ** 2 / N))
    S.append((-1.0) ** j + 0j)
    S.append(np.where(j < N // 2, 1, -1) + 0j)
    S += [np.exp(2j * PI * rng.random(N)) for _ in range(nrand)]
    return S


def Rstar(p, q, nrand):
    d = np.abs(p - q).sum()
    Kd = Kmat(p) - Kmat(q)
    best = (0.0, None, None)
    for u0 in starts(len(p), nrand):
        val, u, v = alt_max(Kd, u0)
        if val > best[0]:
            best = (val, u, v)
    return best[0] / math.sqrt(d), d, best[1], best[2]


# ---------------- families ----------------
def dirichlet_indep(N):
    return (rng.dirichlet(np.ones(N) * rng.choice([0.05, 0.3, 1, 10])),
            rng.dirichlet(np.ones(N) * rng.choice([0.05, 0.3, 1, 10])))


def small_perturb(N):
    p = rng.dirichlet(np.ones(N) * rng.choice([0.1, 1, 10]))
    s = 10 ** rng.uniform(-6, -1)
    return p, (1 - s) * p + s * rng.dirichlet(np.ones(N) * rng.choice([0.1, 1]))


def sparse_delete(N):
    p = np.ones(N) / N if rng.random() < .5 else rng.dirichlet(np.ones(N))
    k = max(1, int(N * 10 ** rng.uniform(-3, -0.3)))
    q = p.copy()
    q[rng.choice(N, size=min(k, N - 1), replace=False)] = 0
    return p, q


def periodic_delete(N):
    p = np.ones(N) / N
    per = int(rng.integers(2, 6))
    L = min(N, max(per, int(N * 10 ** rng.uniform(-2.5, 0))))
    s = int(rng.integers(0, N - L + 1))
    j = np.arange(s, s + L)
    q = p.copy()
    q[j[(j % per) == rng.integers(0, per)]] = 0
    return p, q


def adjacent_moves(N):
    p = np.ones(N) / N if rng.random() < .5 else rng.dirichlet(np.ones(N) * 2)
    eps = 10 ** rng.uniform(-4, -0.5) * p.min()
    m = max(1, int((N - 1) * rng.uniform(0.01, 0.5)))
    q = p.copy()
    for j in rng.choice(N - 1, size=min(m, N - 1), replace=False):
        e = eps * (rng.choice([-1, 1]) if rng.random() < .5 else 1)
        q[j] += e
        q[j + 1] -= e
    return p, q


def tiny_cells(N):
    p = np.zeros(N)
    p[0::2] = 1.0
    p[1::2] = 10 ** rng.uniform(-7, -2)
    p = norm(p)
    q = p.copy()
    q[1::2] = p[1::2] * rng.uniform(0, 1) if rng.random() < .5 else 0
    return p, q


def geometric(N):
    r = 10 ** rng.uniform(-3, 3)
    p = norm(r ** (np.arange(N) / max(1, N - 1)))
    if rng.random() < .3:
        p = p[rng.permutation(N)]
    mode = rng.integers(0, 3)
    if mode == 0:
        q = p.copy()
        q[rng.choice(N, size=max(1, N // 10), replace=False)] = 0
    elif mode == 1:
        q = p * np.exp(rng.normal(size=N) * 10 ** rng.uniform(-4, -1))
    else:
        q = p[::-1] * 1e-3 + p
    return p, q


def cantor_lengths(N):
    t = rng.uniform(0.05, 0.45)
    segs = [1.0]
    while len(segs) * 3 <= N:
        segs = [x * f for x in segs for f in (t, 1 - 2 * t, t)]
    segs = segs + [segs[-1] * 1e-3] * (N - len(segs))
    return norm(np.array(segs))


def cantor(N):
    p = cantor_lengths(N)
    q = p.copy()
    mode = rng.integers(0, 3)
    if mode == 0:
        q[1::3] *= rng.uniform(0, 1)
    elif mode == 1:
        q[0::3] *= (1 + 10 ** rng.uniform(-4, -1))
    else:
        q = cantor_lengths(N) if rng.random() < .5 else p * (1 + 1e-3 * rng.normal(size=N))
    return p, q


def alternate(N):
    s = 10 ** rng.uniform(-6, 0)
    return np.ones(N) / N, norm(1 + s * (-1.0) ** np.arange(N))


def sublist(N):
    sizes = rng.integers(1, int(rng.choice([2, 10, 100])) + 1, size=N)
    ncol = int(rng.choice([2, 3, 8]))
    bias = rng.dirichlet(np.ones(ncol) * rng.choice([0.2, 1, 5]), size=N)
    counts = np.array([rng.multinomial(sz, b) for sz, b in zip(sizes, bias)])
    c = int(np.argmax(counts.sum(axis=0)))
    return norm(sizes), norm(counts[:, c])


FAMILIES = dict(dirichlet_indep=dirichlet_indep, small_perturb=small_perturb, sparse_delete=sparse_delete,
                periodic_delete=periodic_delete, adjacent_moves=adjacent_moves, tiny_cells=tiny_cells,
                geometric=geometric, cantor=cantor, alternate=alternate, sublist=sublist)
TRIALS = {2: 60, 4: 60, 8: 40, 16: 30, 32: 20, 64: 12, 128: 6, 256: 3, 512: 2}
NRAND = {2: 3, 4: 3, 8: 3, 16: 3, 32: 2, 64: 2, 128: 1, 256: 1, 512: 1}


def main():
    t0 = time.time()
    overall = (0.0, None)
    for N, trials in TRIALS.items():
        rowbest = (0.0, None)
        row = []
        for name, fam in FAMILIES.items():
            best = 0.0
            for _ in range(trials):
                p, q = fam(N)
                p, q = norm(p), norm(q)
                if np.abs(p - q).sum() < 1e-9:
                    continue
                R, d, u, v = Rstar(p, q, NRAND[N])
                if R > best:
                    best = R
                if R > rowbest[0]:
                    rowbest = (R, (name, p, q, u, v, d))
            row.append((name, best))
        R, (name, p, q, u, v, d) = rowbest
        Rld = float(abs(B_jump_ld(p, u, v) - B_jump_ld(q, u, v))) / math.sqrt(d)
        print(f"N={N:5d}  " + "  ".join(f"{nm} {b:.4f}" for nm, b in row))
        print(f"         best {R:.4f} ({name}, ||p-p'||_1 = {d:.2e}; extended precision {Rld:.4f})  [{time.time() - t0:.0f}s]",
              flush=True)
        if R > overall[0]:
            overall = (R, (N, name))
    print(f"\nfirst_cell family (equal cells, p' with delta/2 more mass in the first cell):")
    for delta in (0.002, 0.02):
        for N in (128, 256, 512, 1024):
            p = np.ones(N) / N
            q = p.copy()
            q[0] += delta / 2
            q[1:] *= (1 - q[0]) / (1 - p[0])
            R, d, u, v = Rstar(p, q, 0)
            print(f"  delta={delta:g} N={N:5d}: R = {R:.4f}  [{time.time() - t0:.0f}s]", flush=True)
            if R > overall[0]:
                overall = (R, (N, 'first_cell'))
    R, (N, name) = overall
    lower = 2 * math.sqrt(2) * 2 / math.tan(PI / 8)
    print(f"\nLargest R found: {R:.4f} (N={N}, {name}).  For comparison, the constant of Lemma (7) satisfies "
          f"C_7 = 2 sqrt2 C_J/pi >= 4 sqrt2 cot(pi/8) = {lower:.4f}, since C_J >= 2 pi A_4 and A_4 >= cot(pi/8).")


if __name__ == "__main__":
    main()
