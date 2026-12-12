#!/usr/bin/env python3
"""Section 8 on small instances: the bound (2), Lemmas 8.1 to 8.3, the array bound (4),
the cancellation bound (3a) and the recovery bound (3b), with the constants of the text.

The statements of Section 8 are about a uniformly random point x of Z/2^m and a
ranking Y (a bijection onto {0, ..., n-1}).  The parameters L and T of Section 4.2
need m >= 64, far beyond exhaustive computation, so the bounds are tested here in the
general form in which the proofs establish them, for every small m and every choice
of the free indices, with the constants exactly as in the text:

  (2)   H(X_j | Y_j) <= k0 and H(Y_j | X_j) <= k0 for every j, where k0 = log2(2K) and
        K is the least number for which constraint 4 holds for this Y.
  8.1   E_x ||mu_{W|Z}(x) - mu_{W|Z'}(x)||_1^2 <= 4 ln2 (H(W|Z') - H(W|Z)) for Z refining Z'
        (random labellings).
  8.2   Pr[M != mode guess from V'] <= ln2 H(M | V') (random labellings).
  8.3   N = X_a(s - x) takes at most two values on each class of X_(a+u), two values on
        at most 2^a classes, and H(N | X_(a+u)) <= 2^-u (all s, a, u, m <= 9).
  (4)   for 1 <= u <= v <= T <= m:
        E_(a in 0..m-T) H(X_(a+u) | X_a, Y_(a+v)) <= m/(m-T+1) * u k0 / (v-u+1),
        where k0 = max_j H(X_j | Y_j) (this is all the proof uses; it is at most the
        k0 of (2)).
  (3a)  per frequency: ||E_U f_r||^2 <= 4 ln2 (H(Y_t | Z_(r+1)) - H(Y_t | Z_r)) with
        U = (X_a, Y_t), Z_k = (X_a, low_k), f_r(x) = exp(2 pi i 2^r x / n); summed over
        all r in {a, ..., m-1}: sum_r ||E_U f_r||^2 <= 4 ln2 H(Y_t | X_a) <= 4 ln2 (k0 + t - a);
        and the text's form E_r ||E_U f||^2 <= 4 ln2 (2L + k0)/L^2 with L = 2 (t = a + 4,
        r = a+4, ..., a+7), wherever m allows it.
  (3b)  ||f_r - E_(X_a,Y_t) f_r||^2 <= 2 (2 pi 2^(r-a-u))^2 + 8 ln2 H(X_(a+u) | X_a, Y_t)
        for a <= r < a + u <= m and every t (with u = 3L^2, t = a + L^4 and
        r <= a + 2L^2 - 1 this is the first bound of (3b)).

Rankings: identity, reversal, bit reversal, random, local and block shuffles, a
rotation, a reflection, bit rotations and an xor (fixed seed).  m = 6..10 for (2) and
(4), m = 6..9 for (3a) and (3b).

Run: python3 sec8_entropy.py      (numpy; running times in output/timings.txt)
"""
import math
import numpy as np

rng = np.random.default_rng(1)
LN2 = math.log(2)


def keys(*labels):
    """Combine integer label arrays into one integer label array (same classes)."""
    out = np.zeros(len(labels[0]), dtype=np.int64)
    for l in labels:
        l = np.asarray(l, dtype=np.int64)
        _, inv = np.unique(l, return_inverse=True)
        out = out * (inv.max() + 1) + inv
    _, out = np.unique(out, return_inverse=True)
    return out


def H(*labels):
    _, c = np.unique(keys(*labels), return_counts=True)
    p = c / c.sum()
    return float(-(p * np.log2(p)).sum())


def Hc(target, cond):
    """H(target | cond), each a list of label arrays."""
    if not cond:
        return H(*target)
    return H(*(target + cond)) - H(*cond)


def condmean(vals, labels):
    k = keys(*labels)
    s = np.bincount(k, weights=vals.real) + 1j * np.bincount(k, weights=vals.imag)
    c = np.bincount(k)
    return (s / c)[k]


def rankings(m):
    n = 2 ** m
    x = np.arange(n)
    out = {'identity': x.copy(), 'reverse': n - 1 - x,
           'bitrev': np.array([int(format(v, f'0{m}b')[::-1], 2) for v in x]),
           'random': rng.permutation(n)}
    for c in (2, m // 2, m - 2):
        y = x.copy()
        for b in range(0, n, 2 ** c):
            y[b:b + 2 ** c] = b + rng.permutation(2 ** c)
        out[f'localshuffle{c}'] = y
    for c in (2, m // 2):
        blocks = rng.permutation(2 ** (m - c))
        out[f'blockshuffle{c}'] = (blocks[x >> c] << c) | (x & (2 ** c - 1))
    out['rotate_half'] = (x + n // 2) % n
    out['reflect7'] = (7 - x) % n
    out['bitrot1'] = ((x << 1) | (x >> (m - 1))) & (n - 1)
    out['bitrot_half'] = ((x << (m // 2)) | (x >> (m - m // 2))) & (n - 1)
    out['xor_mid'] = x ^ (1 << (m // 2))
    for k, v in out.items():
        assert sorted(v.tolist()) == list(range(n)), k
    return out


def test_2_and_4():
    tests = viol = 0
    worst4 = 0.0
    worst2 = 0.0
    for m in range(6, 11):
        n = 2 ** m
        x = np.arange(n)
        for name, Y in rankings(m).items():
            X = [x >> (m - j) for j in range(m + 1)]
            Yp = [Y >> (m - j) for j in range(m + 1)]
            pairs = [len(np.unique(X[j] * 2 ** j + Yp[j])) for j in range(m + 1)]
            K = max(math.ceil(pairs[j] / (2 * 2 ** j)) for j in range(m + 1))
            k0_2 = math.log2(2 * K)
            hxy = [Hc([X[j]], [Yp[j]]) for j in range(m + 1)]
            hyx = [Hc([Yp[j]], [X[j]]) for j in range(m + 1)]
            for j in range(m + 1):
                tests += 1
                if max(hxy[j], hyx[j]) > k0_2 + 1e-9:
                    viol += 1
                    print('VIOLATION (2)', m, name, j, hxy[j], hyx[j], k0_2)
                if k0_2 > 0:
                    worst2 = max(worst2, max(hxy[j], hyx[j]) / k0_2)
            k0 = max(hxy[1:])
            cache = {}

            def h(a, u, t):
                if (a, u, t) not in cache:
                    cache[(a, u, t)] = Hc([X[a + u]], [X[a], Yp[t]])
                return cache[(a, u, t)]
            for T in range(1, m + 1):
                for v in range(1, T + 1):
                    for u in range(1, v + 1):
                        lhs = np.mean([h(a, u, a + v) for a in range(0, m - T + 1)])
                        rhs = m / (m - T + 1) * u * k0 / (v - u + 1)
                        tests += 1
                        if lhs > rhs + 1e-9:
                            viol += 1
                            print('VIOLATION (4)', m, name, T, u, v, lhs, rhs)
                        if rhs > 0:
                            worst4 = max(worst4, lhs / rhs)
    print(f"(2) and (4): m=6..10, {tests} inequalities, violations {viol}; "
          f"largest H/k0 in (2): {worst2:.4f}; largest lhs/rhs in (4): {worst4:.4f}")
    return viol


def test_lemmas_81_82():
    viol = 0
    w81 = w82 = 0.0
    for t in range(3000):
        n = int(rng.integers(8, 200))
        nz = int(rng.integers(1, 20))
        Zp = rng.integers(0, max(1, nz // 3 + 1), size=n)
        Z = keys(Zp, rng.integers(0, nz, size=n))          # Z refines Z'
        W = rng.integers(0, int(rng.integers(2, 8)), size=n)
        # the law of W on each class, as a vector per point
        vals = np.unique(W)
        dist = 0.0
        for w in vals:
            ind = (W == w).astype(float)
            dist = dist + np.abs(condmean(ind, [Z]) - condmean(ind, [Zp]))
        lhs = np.mean(dist.real ** 2)
        rhs = 4 * LN2 * (Hc([W], [Zp]) - Hc([W], [Z]))
        if lhs > rhs + 1e-9:
            viol += 1
            print('VIOLATION 8.1', lhs, rhs)
        if rhs > 1e-12:
            w81 = max(w81, lhs / rhs)
        # Lemma 8.2
        err = 0
        for z in np.unique(Z):
            sel = W[Z == z]
            err += len(sel) - np.bincount(sel).max()
        err /= n
        rhs2 = LN2 * Hc([W], [Z])
        if err > rhs2 + 1e-9:
            viol += 1
            print('VIOLATION 8.2', err, rhs2)
        if rhs2 > 1e-12:
            w82 = max(w82, err / rhs2)
    print(f"Lemma 8.1 and 8.2: 3000 random labellings each, violations {viol}; "
          f"largest lhs/rhs: 8.1 {w81:.4f}, 8.2 {w82:.4f}")
    return viol


def test_lemma83():
    viol = tests = 0
    for m in range(1, 10):
        n = 2 ** m
        x = np.arange(n)
        for s in range(n):
            R = (s - x) % n
            for a in range(0, m + 1):
                Nl = R >> (m - a)
                for u in range(0, m - a + 1):
                    cell = x >> (m - a - u)
                    nvals = np.array([len(np.unique(Nl[cell == c])) for c in range(2 ** (a + u))])
                    tests += 1
                    if nvals.max() > 2 or (nvals == 2).sum() > 2 ** a:
                        viol += 1
                        print('VIOLATION 8.3 count', m, s, a, u)
                    if Hc([Nl], [cell]) > 2.0 ** (-u) + 1e-9:
                        viol += 1
                        print('VIOLATION 8.3 entropy', m, s, a, u)
    print(f"Lemma 8.3: m=1..9, all s, a, u: {tests} cases, violations {viol}")
    return viol


def test_3a_3b():
    viol = tests = 0
    w_step = w_sum = w_text = w_3b = 0.0
    ntext = 0
    for m in range(6, 10):
        n = 2 ** m
        x = np.arange(n)
        X = [x >> (m - j) for j in range(m + 1)]
        low = [x % (2 ** (m - k)) for k in range(m + 1)]
        F = {r: np.exp(2j * np.pi * (2 ** r) * x / n) for r in range(m)}
        for name, Y in rankings(m).items():
            Yp = [Y >> (m - j) for j in range(m + 1)]
            k0 = max(Hc([X[j]], [Yp[j]]) for j in range(1, m + 1))
            for a in range(0, m):
                hZ = {}
                for t in range(a, m + 1):
                    for k in range(a, m + 1):
                        hZ[k] = Hc([Yp[t]], [X[a], low[k]])
                    norms = {}
                    for r in range(a, m):
                        nU = np.mean(np.abs(condmean(F[r], [X[a], Yp[t]])) ** 2)
                        norms[r] = nU
                        rhs = 4 * LN2 * (hZ[r + 1] - hZ[r])
                        tests += 1
                        if nU > rhs + 1e-9:
                            viol += 1
                            print('VIOLATION (3a) step', m, name, a, t, r, nU, rhs)
                        if rhs > 1e-12:
                            w_step = max(w_step, nU / rhs)
                    tot = sum(norms.values())
                    hyx = Hc([Yp[t]], [X[a]])
                    tests += 1
                    if tot > 4 * LN2 * hyx + 1e-9 or hyx > k0 + (t - a) + 1e-9:
                        viol += 1
                        print('VIOLATION (3a) sum', m, name, a, t, tot, hyx)
                    if hyx > 1e-12:
                        w_sum = max(w_sum, tot / (4 * LN2 * hyx))
                    # text form with L = 2: t = a + 4, r = a+4..a+7 (needs a + 8 <= m)
                    if t == a + 4 and a + 8 <= m:
                        avg = np.mean([norms[r] for r in range(a + 4, a + 8)])
                        eps = 4 * LN2 * (2 * 2 + k0) / 4
                        tests += 1
                        ntext += 1
                        if avg > eps + 1e-9:
                            viol += 1
                            print('VIOLATION (3a) text', m, name, a, avg, eps)
                        w_text = max(w_text, avg / eps)
                    # (3b)
                    for u in range(1, m - a + 1):
                        hh = Hc([X[a + u]], [X[a], Yp[t]])
                        for r in range(a, a + u):
                            lhs = np.mean(np.abs(F[r] - condmean(F[r], [X[a], Yp[t]])) ** 2)
                            rhs = 2 * (2 * np.pi * 2.0 ** (r - a - u)) ** 2 + 8 * LN2 * hh
                            tests += 1
                            if lhs > rhs + 1e-9:
                                viol += 1
                                print('VIOLATION (3b)', m, name, a, t, u, r, lhs, rhs)
                            w_3b = max(w_3b, lhs / rhs)
    print(f"(3a) and (3b): m=6..9, {tests} inequalities, violations {viol}")
    print(f"  (3a) largest ratio per frequency ||E_U f_r||^2 / (4 ln2 (H(Y_t|Z_(r+1)) - H(Y_t|Z_r))): {w_step:.4f}")
    print(f"  (3a) largest ratio sum_r ||E_U f_r||^2 / (4 ln2 H(Y_t|X_a)): {w_sum:.4f}")
    print(f"  (3a) text form with L=2 ({ntext} cases): largest ratio E_r||E_U f||^2 / (4 ln2 (2L+k0)/L^2): {w_text:.6f}")
    print(f"  (3b) largest ratio lhs/rhs: {w_3b:.6f}")
    return viol


def main():
    v = test_2_and_4()
    v += test_lemmas_81_82()
    v += test_lemma83()
    v += test_3a_3b()
    print(f"\nTotal violations: {v}")


if __name__ == "__main__":
    main()
