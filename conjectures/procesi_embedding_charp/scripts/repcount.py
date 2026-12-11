"""Shared machinery for parts 1b and 1d: enumerate unital ring homs
rho : R' = F_p x F_p[theta]/(theta^2) -> M_n(B), B a finite commutative F_p-algebra,
i.e. pairs (E, T) with E^2 = E, T^2 = 0, ET = TE = 0, and test compatibility with
the norm N'(x, a + b theta) = x^q (a + b theta), q = n - 1.

rho(x, a + b theta) = x E + a (I - E) + b T.
N(r) . 1_{R'} = (x^q a, x^q a + x^q b theta), so rho(N(r).1) = x^q a I + x^q b T
(we compute it from the A-module structure, not from this shortcut).

B is given by an F_p-basis (b_0 = 1, ..., b_{d-1}) and structure constants C[i,j,k].
"""
import itertools
import numpy as np


class Alg:
    def __init__(self, name, p, C, local):
        self.name = name
        self.p = p
        self.C = np.array(C, dtype=np.int64) % p
        self.d = self.C.shape[0]
        self.local = local
        self.one = np.zeros(self.d, dtype=np.int64)
        self.one[0] = 1


def poly_alg(name, p, k):
    """F_p[y]/(y^k), basis y^i"""
    C = np.zeros((k, k, k), dtype=np.int64)
    for i in range(k):
        for j in range(k):
            if i + j < k:
                C[i, j, i + j] = 1
    return Alg(name, p, C, True)


def F2():
    return Alg("F_2", 2, [[[1]]], True)


def F3():
    return Alg("F_3", 3, [[[1]]], True)


def F4():
    # basis 1, w with w^2 = w + 1
    C = np.zeros((2, 2, 2), dtype=np.int64)
    C[0, 0, 0] = 1
    C[0, 1, 1] = 1
    C[1, 0, 1] = 1
    C[1, 1, 0] = 1
    C[1, 1, 1] = 1
    return Alg("F_4", 2, C, True)


def F2xF2():
    # basis 1 = e1 + e2, e1 ; e1^2 = e1
    C = np.zeros((2, 2, 2), dtype=np.int64)
    C[0, 0, 0] = 1
    C[0, 1, 1] = 1
    C[1, 0, 1] = 1
    C[1, 1, 1] = 1
    return Alg("F_2 x F_2", 2, C, False)


def F2yz():
    # F_2[y,z]/(y^2,z^2), basis 1, y, z, yz
    mon = [(0, 0), (1, 0), (0, 1), (1, 1)]
    C = np.zeros((4, 4, 4), dtype=np.int64)
    for i, a in enumerate(mon):
        for j, b in enumerate(mon):
            s = (a[0] + b[0], a[1] + b[1])
            if s[0] < 2 and s[1] < 2:
                C[i, j, mon.index(s)] = 1
    return Alg("F_2[y,z]/(y^2,z^2)", 2, C, True)


# ---------- arithmetic on arrays of matrices over B: shape (N, n, n, d) ----------

def bmul(B, x, y):
    """elementwise product of arrays (..., d) x (..., d) -> (..., d)"""
    if B.d == 1:
        return (x * y) % B.p
    out = np.einsum('...a,...b,abm->...m', x, y, B.C) % B.p
    return out


def matmul(B, X, Y):
    if B.d == 1:
        return np.matmul(X[..., 0], Y[..., 0])[..., None] % B.p
    # (N,i,j,a),(N,j,k,b) -> (N,i,k,m)
    P = np.einsum('nija,njkb->nikab', X, Y)
    return np.tensordot(P, B.C, axes=([3, 4], [0, 1])) % B.p


def perm_sign(perm):
    s = 1
    perm = list(perm)
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if perm[i] > perm[j]:
                s = -s
    return s


def det(B, X):
    """Leibniz determinant of arrays (N,n,n,d) -> (N,d)"""
    n = X.shape[1]
    N = X.shape[0]
    out = np.zeros((N, B.d), dtype=np.int64)
    for perm in itertools.permutations(range(n)):
        s = perm_sign(perm)
        prod = X[:, 0, perm[0], :]
        for i in range(1, n):
            prod = bmul(B, prod, X[:, i, perm[i], :])
        out = (out + s * prod) % B.p
    return out


def nullspace_mod_p(M, p):
    """M: (rows, cols) integer matrix; returns basis (k, cols) of {v : M v = 0 mod p}"""
    M = M.copy() % p
    rows, cols = M.shape
    pivcols = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), -1, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        pivcols.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in pivcols]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64)
        v[f] = 1
        for i, pc in enumerate(pivcols):
            v[pc] = (-M[i, f]) % p
        basis.append(v)
    return np.array(basis, dtype=np.int64).reshape(len(basis), cols)


# ---------- R' and the norm ----------

def rprime_elements(p):
    return [(x, a, b) for x in range(p) for a in range(p) for b in range(p)]


def norm_times_one(p, q, r):
    """N(r) . 1_{R'} as an element (x, a, b) of R' = F_p x F_p[theta]/theta^2.
    N(xbar, a + b theta) = x^q (a + b theta) in A (x lifted to A as a constant);
    alpha = al0 + al1 theta acts on (x, a + b theta) as (al0 x, al0 a, al0 b + al1 a)."""
    x, a, b = r
    al0 = (pow(x, q, p) * a) % p
    al1 = (pow(x, q, p) * b) % p
    one = (1, 1, 0)
    return ((al0 * one[0]) % p, (al0 * one[1]) % p, (al0 * one[2] + al1 * one[1]) % p)


def rho_of(B, n, E, T, r):
    """E, T: (N,n,n,d); returns rho(r) as (N,n,n,d)"""
    x, a, b = r
    I = identity(B, n)[None]
    return (x * E + a * (I - E) + b * T) % B.p


def identity(B, n):
    I = np.zeros((n, n, B.d), dtype=np.int64)
    for i in range(n):
        I[i, i, 0] = 1
    return I


def compat_mask(B, n, q, E, T, elems=None):
    """boolean (N,) : det(rho(r)) I == rho(N(r).1) for all r in elems"""
    p = B.p
    N = E.shape[0]
    ok = np.ones(N, dtype=bool)
    I = identity(B, n)
    for r in (elems or rprime_elements(p)):
        M = rho_of(B, n, E, T, r)
        dt = det(B, M)  # (N,d)
        lhs = (dt[:, None, None, :] * I[None, :, :, :1]) % p  # det * I  (I entries are 0/1 in basis slot 0)
        rhs = rho_of(B, n, E, T, norm_times_one(p, q, r))
        ok &= np.all(((lhs - rhs) % p) == 0, axis=(1, 2, 3))
    return ok


def injective_mask(B, n, E, T):
    p = B.p
    N = E.shape[0]
    ok = np.ones(N, dtype=bool)
    for r in rprime_elements(p):
        if r == (0, 0, 0):
            continue
        M = rho_of(B, n, E, T, r)
        ok &= np.any(M % p != 0, axis=(1, 2, 3))
    return ok


def failing_elements(B, n, q, E1, T1):
    """list of r where compatibility fails, for a single pair"""
    out = []
    for r in rprime_elements(B.p):
        if not compat_mask(B, n, q, E1[None], T1[None], [r])[0]:
            out.append(r)
    return out


def enumerate_vectors(basis, p, chunk=1 << 20):
    """yield arrays of all F_p-combinations of basis rows, in chunks"""
    k = basis.shape[0]
    total = p ** k
    cols = basis.shape[1]
    if k == 0:
        yield np.zeros((1, cols), dtype=np.int64)
        return
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        coefs = np.zeros((len(idx), k), dtype=np.int64)
        v = idx.copy()
        for j in range(k):
            coefs[:, j] = v % p
            v //= p
        yield (coefs @ basis) % p


def T_solution_basis(B, n, E):
    """basis of {T : E T = 0 and T E = 0} as F_p-vectors of length n*n*d"""
    m = n * n * B.d
    cols = []
    for j in range(m):
        T = np.zeros(m, dtype=np.int64)
        T[j] = 1
        T = T.reshape(1, n, n, B.d)
        ET = matmul(B, E[None], T)
        TE = matmul(B, T, E[None])
        cols.append(np.concatenate([ET.ravel(), TE.ravel()]))
    L = np.array(cols, dtype=np.int64).T  # (2m, m)
    return nullspace_mod_p(L, B.p)


def process_E(B, n, q, E, stats, want_injective=True, skip_if_T_independent_fail_and_kernel_bigger_than=None):
    """enumerate all T for fixed idempotent E; update stats dict"""
    p = B.p
    basis = T_solution_basis(B, n, E)
    k = basis.shape[0]
    # T-independent compatibility: elements with b = 0
    b0 = [r for r in rprime_elements(p) if r[2] == 0]
    Tz = np.zeros((1, n, n, B.d), dtype=np.int64)
    tind_ok = compat_mask(B, n, q, E[None], Tz, b0)[0]
    if (skip_if_T_independent_fail_and_kernel_bigger_than is not None and not tind_ok
            and p ** k > skip_if_T_independent_fail_and_kernel_bigger_than):
        stats['skipped_E'].append((E.copy(), k))
        return
    for V in enumerate_vectors(basis, p):
        T = V.reshape(-1, n, n, B.d)
        T2 = matmul(B, T, T)
        sq0 = np.all(T2 == 0, axis=(1, 2, 3))
        T = T[sq0]
        if len(T) == 0:
            continue
        Eb = np.broadcast_to(E, T.shape).copy()
        stats['homs'] += len(T)
        if tind_ok:
            cm = compat_mask(B, n, q, Eb, T)
        else:
            cm = np.zeros(len(T), dtype=bool)
        stats['compat'] += int(cm.sum())
        Tnz = np.any(T != 0, axis=(1, 2, 3))
        bad = cm & Tnz
        stats['compat_Tnonzero'] += int(bad.sum())
        if bad.any() and len(stats['examples']) < 5:
            i = np.nonzero(bad)[0][0]
            stats['examples'].append((E.copy(), T[i].copy()))
        if want_injective:
            inj = injective_mask(B, n, Eb, T)
            stats['inj_noncompat'] += int((inj & ~cm).sum())
            stats['inj'] += int(inj.sum())
            stats['inj_compat'] += int((inj & cm).sum())


def new_stats():
    return dict(homs=0, compat=0, compat_Tnonzero=0, inj=0, inj_noncompat=0, inj_compat=0,
                examples=[], skipped_E=[])


def all_idempotents(B, n, chunk=1 << 18):
    """full enumeration of E in M_n(B) with E^2 = E"""
    m = n * n * B.d
    basis = np.eye(m, dtype=np.int64)
    out = []
    for V in enumerate_vectors(basis, B.p, chunk):
        E = V.reshape(-1, n, n, B.d)
        E2 = matmul(B, E, E)
        ok = np.all(E2 == E, axis=(1, 2, 3))
        out.append(E[ok])
    return np.concatenate(out)


def diag_idempotents(B, n):
    out = []
    for r in range(n + 1):
        E = np.zeros((n, n, B.d), dtype=np.int64)
        for i in range(r):
            E[i, i, 0] = 1
        out.append(E)
    return out
