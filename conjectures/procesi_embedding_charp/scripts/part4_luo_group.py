#!/usr/bin/env python3
"""Checks for section 5 of PROOF.md (the group G = 2_+^{1+4} of order 32, Luo's group).

Part 4a. The explicit degree-2 determinant on G over the 8-dimensional F_2-algebra
         A_1 = F_2[y_1..y_6]/(y_i y_j (i != j), y_i^2 - y_1^2), theta := y_1^2:
         D = 1 on G, T(g) = y_i on the i-th of the six classes {g, gz} of elements of
         order 4, T(z) = theta, T = 0 elsewhere (z = a^2, the central involution).
         (i)  the relations of [C] Lemma 1.9 for all 32 x 32 pairs (g, h);
         (ii) independently of that lemma: D(u v) = D(u) D(v) as an identity of
              polynomials in the 64 coefficients of u and v, where
              D(sum u_g g) = sum u_g^2 + sum_{g<h} u_g u_h (T(g)T(h) - T(gh));
         (iii) negative controls: three altered T fail (i).
Part 4b. Every homomorphism G -> GL_2(B) for B = Z/4, Z/8, F_2[e]/(e^2), (Z/4)[e]/(e^2):
         2 (rho(z) - 1) = 0 and trace(rho(z)) = 2 always; count those with rho(z) != 1.
Part 4c. An explicit representation G -> GL_2(B) with rho(z) != 1 (so trace rho(z) = 2 is not
         just "z acts trivially"): B = F_2[x,y,u,v]/(x^2-u^2, xy-x^2, uv-u^2, yu, xv, m^3),
         a = 1 + xP, b = 1 + yQ, c = 1 + uP, d = 1 + vQ, P = [[0,1],[1,0]], Q = [[0,1],[0,0]].

Run:  python3 part4_luo_group.py        (about a minute)
"""
import itertools
import sys

# ----------------------------------------------------------------------------- the group
def mat_mul(A, B):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)) for i in range(n))

def kron(A, B):
    n, m = len(A), len(B)
    return tuple(tuple(A[i // m][j // m] * B[i % m][j % m] for j in range(n * m)) for i in range(n * m))

I2 = ((1, 0), (0, 1))
J = ((0, -1), (1, 0))      # order 4, J^2 = -1
K = ((1, 0), (0, -1))      # order 2, K J K = J^-1
ga, gb, gc, gd = kron(J, I2), kron(K, I2), kron(I2, J), kron(I2, K)
ONE = kron(I2, I2)

def closure(gens):
    seen = {ONE}
    frontier = [ONE]
    while frontier:
        new = []
        for g in frontier:
            for s in gens:
                h = mat_mul(g, s)
                if h not in seen:
                    seen.add(h)
                    new.append(h)
        frontier = new
    return sorted(seen)

G = closure([ga, gb, gc, gd])
assert len(G) == 32
idx = {g: i for i, g in enumerate(G)}
MUL = [[idx[mat_mul(g, h)] for h in G] for g in G]
INV = [next(j for j in range(32) if MUL[i][j] == idx[ONE]) for i in range(32)]
e, a, b, c, d = idx[ONE], idx[ga], idx[gb], idx[gc], idx[gd]
z = MUL[a][a]

def check_presentation():
    m = lambda *w: __import__("functools").reduce(lambda x, y: MUL[x][y], w, e)
    assert m(a, a, a, a) == e and m(b, b) == e and m(d, d) == e
    assert m(c, c) == z and m(b, a, b) == INV[a]
    assert m(a, c) == m(c, a) and m(a, d) == m(d, a) and m(b, c) == m(c, b) and m(b, d) == m(d, b)
    assert m(d, c, d) == m(z, c)
    centre = [g for g in range(32) if all(MUL[g][h] == MUL[h][g] for h in range(32))]
    assert sorted(centre) == sorted([e, z])
    print("group: order 32, Luo's presentation holds, centre = {1, z}")

# ----------------------------------------------------------------------------- the ring A_1
# basis 1, y_1, ..., y_6, theta; an element is an 8-bit mask (bit 0 = 1, bit i = y_i,
# bit 7 = theta).  Products: y_i y_j = 0 (i != j), y_i^2 = theta, theta * (anything
# without constant term) = 0.
def amul(p, q):
    p0, q0 = p & 1, q & 1
    r = 0
    if p0:
        r ^= q
    if q0:
        r ^= p
    if p0 and q0:
        r ^= 1                                   # the constant term was added twice
    if bin((p >> 1) & (q >> 1) & 0b111111).count("1") & 1:
        r ^= 0b10000000                          # sum_i p_i q_i * theta
    return r

THETA = 0b10000000
def Y(i):                                        # i = 1..6
    return 1 << i

def make_T(special):
    T = [0] * 32
    for g, val in special.items():
        T[g] = val
    return T

def lemma19_holds(T):
    """[C] Lemma 1.9 with D = 1 in characteristic 2: T(1) = 2 = 0, T(gh) = T(hg),
    T(g^-1 h) + T(g)T(h) + T(gh) = 0."""
    if T[e] != 0:
        return False
    for g in range(32):
        for h in range(32):
            if T[MUL[g][h]] != T[MUL[h][g]]:
                return False
            if T[MUL[INV[g]][h]] ^ amul(T[g], T[h]) ^ T[MUL[g][h]]:
                return False
    return True

def multiplicative(T):
    """D(uv) = D(u)D(v) as polynomials in u_0..u_31, v_0..v_31 over A_0.
    A polynomial is a dict {monomial: coefficient in A_0}; a monomial is a sorted tuple of
    variable indices (u_g -> g, v_h -> 32 + h)."""
    cross = {}
    for g in range(32):
        for h in range(g + 1, 32):
            cc = amul(T[g], T[h]) ^ T[MUL[g][h]]
            if cc:
                cross[(g, h)] = cc
    # symmetric in (g, h)? needed for the formula to make sense
    for g in range(32):
        for h in range(32):
            assert amul(T[g], T[h]) ^ T[MUL[g][h]] == amul(T[h], T[g]) ^ T[MUL[h][g]]

    def add(P, mono, coef):
        if coef:
            v = P.get(mono, 0) ^ coef
            if v:
                P[mono] = v
            else:
                P.pop(mono, None)

    # D(u), D(v)
    def D_of(offset):
        P = {}
        for g in range(32):
            add(P, (offset + g, offset + g), 1)
        for (g, h), cc in cross.items():
            add(P, (offset + g, offset + h), cc)
        return P
    Du, Dv = D_of(0), D_of(32)
    rhs = {}
    for m1, c1 in Du.items():
        for m2, c2 in Dv.items():
            add(rhs, tuple(sorted(m1 + m2)), amul(c1, c2))
    # w = u v: w_k = sum_{g h = k} u_g v_h
    terms = [[] for _ in range(32)]
    for g in range(32):
        for h in range(32):
            terms[MUL[g][h]].append((g, 32 + h))
    lhs = {}
    for k in range(32):                      # w_k^2 = sum of squares in characteristic 2
        for (ug, vh) in terms[k]:
            add(lhs, (ug, ug, vh, vh), 1)
    for (k, l), cc in cross.items():         # cc * w_k * w_l
        for (ug, vh) in terms[k]:
            for (ug2, vh2) in terms[l]:
                add(lhs, tuple(sorted((ug, ug2, vh, vh2))), cc)
    return lhs == rhs, len(lhs), len(rhs)

def part4a():
    # self-test of the ring: associativity and commutativity on all 256^2 / sampled triples
    import random
    rng = random.Random(1)
    for _ in range(20000):
        p, q, r = rng.randrange(256), rng.randrange(256), rng.randrange(256)
        assert amul(p, q) == amul(q, p) and amul(amul(p, q), r) == amul(p, amul(q, r))
        assert amul(p, q ^ r) == amul(p, q) ^ amul(p, r)
    order4 = [g for g in range(32) if MUL[g][g] == z]
    invols = [g for g in range(32) if MUL[g][g] == e and g != e]
    assert len(order4) == 12 and len(invols) == 19
    classes = sorted({tuple(sorted((g, MUL[g][z]))) for g in order4})
    assert len(classes) == 6
    spec = {z: THETA}
    for i, cl in enumerate(classes, start=1):
        for g in cl:
            spec[g] = Y(i)
    T = make_T(spec)
    assert lemma19_holds(T)
    print("4a(i)  PASS  [C] Lemma 1.9 relations hold (T = y_i on the six classes of order 4, "
          "T(z) = theta, D = 1)")
    ok, n1, n2 = multiplicative(T)
    assert ok
    print(f"4a(ii) PASS  D(uv) = D(u)D(v) as polynomials ({n1} monomials each side)")
    bad = []
    s1 = dict(spec); s1[z] = 0; bad.append(make_T(s1))                 # T(z) = 0
    s2 = dict(spec)
    for g in classes[0]:
        s2[g] = 0
    bad.append(make_T(s2))                                             # one class set to 0
    s3 = dict(spec); s3[b] = Y(1); s3[MUL[b][z]] = Y(1); bad.append(make_T(s3))   # an involution
    s4 = {z: THETA}                                                    # only T(z) nonzero
    bad.append(make_T(s4))
    assert not any(lemma19_holds(Tb) for Tb in bad)
    print("4a(iii) PASS four altered T are rejected")

# ----------------------------------------------------------------------------- representations
class Ring:
    """Finite commutative ring with elements 0..n-1 and tables."""
    def __init__(self, name, n, add, mul, one, two):
        self.name, self.n, self.add, self.mul, self.one, self.two = name, n, add, mul, one, two
        self.neg = [next(y for y in range(n) if add[x][y] == 0) for x in range(n)]

def ring_Zn(n):
    return Ring(f"Z/{n}", n, [[(x + y) % n for y in range(n)] for x in range(n)],
                [[(x * y) % n for y in range(n)] for x in range(n)], 1, 2 % n)

def ring_dual(n):
    """(Z/n)[e]/(e^2): element p + q e encoded as p + n q."""
    N = n * n
    add = [[((x % n + y % n) % n) + n * ((x // n + y // n) % n) for y in range(N)] for x in range(N)]
    mul = [[((x % n) * (y % n) % n) + n * (((x % n) * (y // n) + (x // n) * (y % n)) % n)
            for y in range(N)] for x in range(N)]
    return Ring(f"(Z/{n})[e]/(e^2)", N, add, mul, 1, 2 % n)

def part4b(R):
    n, add, mul = R.n, R.add, R.mul
    def mm(A, B):
        return (add[mul[A[0]][B[0]]][mul[A[1]][B[2]]], add[mul[A[0]][B[1]]][mul[A[1]][B[3]]],
                add[mul[A[2]][B[0]]][mul[A[3]][B[2]]], add[mul[A[2]][B[1]]][mul[A[3]][B[3]]])
    Id = (R.one, 0, 0, R.one)
    mats = list(itertools.product(range(n), repeat=4))
    inv = {}
    for A in mats:                                   # units: A * adj(A) = det * 1 with det a unit
        det = add[mul[A[0]][A[3]]][R.neg[mul[A[1]][A[2]]]]
        dinv = next((y for y in range(n) if mul[det][y] == R.one), None)
        if dinv is not None:
            adj = (A[3], R.neg[A[1]], R.neg[A[2]], A[0])
            inv[A] = tuple(mul[dinv][t] for t in adj)
    units = list(inv)
    invol = [A for A in units if mm(A, A) == Id]
    ord4 = [A for A in units if mm(mm(A, A), mm(A, A)) == Id]
    total = nontrivial = 0
    for A in ord4:
        Z = mm(A, A)
        Ainv = inv[A]
        twoZ = tuple(add[t][t] for t in Z)
        twoI = tuple(add[t][t] for t in Id)
        trZ = add[Z[0]][Z[3]]
        Bs = [B for B in invol if mm(mm(B, A), B) == Ainv]
        if not Bs:
            continue
        Cs = [C for C in ord4 if mm(C, C) == Z and mm(A, C) == mm(C, A)]
        Ds = [Dm for Dm in invol if mm(A, Dm) == mm(Dm, A)]
        for B in Bs:
            CsB = [C for C in Cs if mm(B, C) == mm(C, B)]
            DsB = [Dm for Dm in Ds if mm(B, Dm) == mm(Dm, B)]
            for C in CsB:
                ZC = mm(Z, C)
                for Dm in DsB:
                    if mm(mm(Dm, C), Dm) == ZC:
                        total += 1
                        assert twoZ == twoI, (R.name, A, B, C, Dm)
                        assert trZ == R.two, (R.name, A, B, C, Dm)
                        if Z != Id:
                            nontrivial += 1
    print(f"4b  PASS  {R.name}: {total} homomorphisms G -> GL_2, all with 2(rho(z)-1) = 0 and "
          f"trace rho(z) = 2; rho(z) != 1 in {nontrivial} of them")

def part4c():
    # B has basis 1, x, y, u, v, x2, y2, v2, xu, yv over F_2 (degree >= 3 is zero).
    names = ["1", "x", "y", "u", "v", "x2", "y2", "v2", "xu", "yv"]
    pos = {n: i for i, n in enumerate(names)}
    deg1 = {("x", "x"): "x2", ("x", "y"): "x2", ("x", "u"): "xu", ("x", "v"): None,
            ("y", "y"): "y2", ("y", "u"): None, ("y", "v"): "yv",
            ("u", "u"): "x2", ("u", "v"): "x2", ("v", "v"): "v2"}
    def bmul(p, q):
        r = 0
        for i in range(10):
            if not (p >> i) & 1:
                continue
            for j in range(10):
                if not (q >> j) & 1:
                    continue
                if i == 0:
                    r ^= 1 << j
                elif j == 0:
                    r ^= 1 << i
                elif i <= 4 and j <= 4:
                    key = (names[i], names[j]) if (names[i], names[j]) in deg1 else (names[j], names[i])
                    t = deg1[key]
                    if t is not None:
                        r ^= 1 << pos[t]
        return r
    import random
    rng = random.Random(2)
    for _ in range(3000):                                  # B is a commutative ring
        p, q, r3 = rng.randrange(1024), rng.randrange(1024), rng.randrange(1024)
        assert bmul(p, q) == bmul(q, p) and bmul(bmul(p, q), r3) == bmul(p, bmul(q, r3))
        assert bmul(p, q ^ r3) == bmul(p, q) ^ bmul(p, r3)
    def mm(A, Bm):
        return (bmul(A[0], Bm[0]) ^ bmul(A[1], Bm[2]), bmul(A[0], Bm[1]) ^ bmul(A[1], Bm[3]),
                bmul(A[2], Bm[0]) ^ bmul(A[3], Bm[2]), bmul(A[2], Bm[1]) ^ bmul(A[3], Bm[3]))
    Id = (1, 0, 0, 1)
    def one_plus(var, M):                                  # 1 + var * M, M a 0/1 matrix
        v = 1 << pos[var]
        return tuple(Id[k] ^ (v if M[k] else 0) for k in range(4))
    P, Q = (0, 1, 1, 0), (0, 1, 0, 0)
    A_, B_, C_, D_ = one_plus("x", P), one_plus("y", Q), one_plus("u", P), one_plus("v", Q)
    Z = mm(A_, A_)
    assert mm(Z, Z) == Id and mm(B_, B_) == Id and mm(D_, D_) == Id and mm(C_, C_) == Z
    assert mm(mm(mm(B_, A_), B_), A_) == Id
    assert mm(A_, C_) == mm(C_, A_) and mm(A_, D_) == mm(D_, A_)
    assert mm(B_, C_) == mm(C_, B_) and mm(B_, D_) == mm(D_, B_)
    assert mm(mm(D_, C_), D_) == mm(Z, C_)
    assert Z != Id and Z == (1 ^ (1 << pos["x2"]), 0, 0, 1 ^ (1 << pos["x2"]))
    assert (Z[0] ^ Z[3]) == 0                              # trace = 0 = 2 in characteristic 2
    print("4c  PASS  explicit representation over a 10-dimensional F_2-algebra with "
          "rho(z) = 1 + x^2 != 1 (all ten relations hold, trace rho(z) = 2)")

if __name__ == "__main__":
    check_presentation()
    part4a()
    part4c()
    for R in (ring_Zn(2), ring_Zn(4), ring_dual(2), ring_Zn(8)):
        part4b(R)
    if "--big" in sys.argv:
        part4b(ring_dual(4))
    print("ALL PASS")
