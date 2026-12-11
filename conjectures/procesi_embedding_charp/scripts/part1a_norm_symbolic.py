"""Part 1a: symbolic checks of the degree-(p^k+1)... norm N'(xbar, b) = x^(p^k) b
on R' = A/(theta) x A, A = F_p[theta]/(theta^2), over the generic A-algebra
B = A[x0,x1,u,b0,b1,...] (polynomial ring; identities in free variables imply
them for every commutative A-algebra B).

Cases run: (p,q) = (2,2) [the claim: N = x^2 b, degree 3],
and as extra (p,q) = (3,3) [x^3 b, degree 4], (2,4) [x^4 b, degree 5].
Elements of B (x) R' = B/thetaB x B are pairs (xbar, b); a scalar c acts as (cbar, c).
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from polyring import Ring

results = []


def check(name, ok):
    results.append((name, ok))
    print(("PASS" if ok else "FAIL") + "  " + name)


def run(p, q):
    deg = q + 1
    R = Ring(p, ['th', 'x0', 'x1', 'u', 'b0', 'b1', 'y0', 'y1', 'c0', 'c1', 'd0', 'd1', 't'],
             nil={'th': 2})
    th = R.var('th')
    V = R.var

    def gen(a, b):  # generic element a + theta*b of B
        return R.add(V(a), R.mul(th, V(b)))

    x = gen('x0', 'x1')
    b = gen('b0', 'b1')
    u = V('u')
    tag = f"[p={p}, N=x^{q} b, degree {deg}]"

    def N(xv, bv):
        return R.mul(R.pow(xv, q), bv)

    # well defined: (x + theta u)^q b = x^q b
    lhs = N(R.add(x, R.mul(th, u)), b)
    check(f"{tag} well defined: (x+theta*u)^q b == x^q b", R.is_zero(R.sub(lhs, N(x, b))))
    # multiplicative
    y = gen('y0', 'y1')
    d = gen('d0', 'd1')
    lhs = N(R.mul(x, y), R.mul(b, d))
    rhs = R.mul(N(x, b), N(y, d))
    check(f"{tag} multiplicative N(r s) == N(r) N(s)", R.is_zero(R.sub(lhs, rhs)))
    check(f"{tag} N(1) == 1", N(R.const(1), R.const(1)) == R.const(1))
    # homogeneous: c.(xbar,b) = (c xbar, c b)
    c = gen('c0', 'c1')
    lhs = N(R.mul(c, x), R.mul(c, b))
    rhs = R.mul(R.pow(c, deg), N(x, b))
    check(f"{tag} homogeneous of degree {deg}", R.is_zero(R.sub(lhs, rhs)))
    # CH: chi_a(t) = N_{B[t]}(t - a) = (t - x)^q (t - b)
    t = V('t')
    chi = N(R.sub(t, x), R.sub(t, b))
    expected = R.mul(R.pow(R.sub(t, x), q), R.sub(t, b))
    check(f"{tag} chi_a(t) == (t-x)^q (t-b)", R.is_zero(R.sub(chi, expected)))
    coeffs = R.coeff_in(chi, 't')
    # evaluate at a = (xbar, b): sum k_i a^i, scalar k acts as (kbar, k)
    comp1 = {}
    comp2 = {}
    for i, k in coeffs.items():
        comp1 = R.add(comp1, R.mul(k, R.pow(x, i)))
        comp2 = R.add(comp2, R.mul(k, R.pow(b, i)))
    comp1 = R.subs_zero(comp1, 'th')  # first component lives in B/theta B
    check(f"{tag} chi_a(a) == 0 in B/thetaB x B", R.is_zero(comp1) and R.is_zero(comp2))


for p, q in [(2, 2), (3, 3), (2, 4)]:
    run(p, q)

# negative controls: the checker must detect non-well-definedness of x^q b when p does not divide q
print("-- negative controls (each should report that the identity FAILS) --")
for p, q in [(2, 1), (2, 3), (3, 2)]:
    R = Ring(p, ['th', 'x', 'u', 'b'], nil={'th': 2})
    x, u, b, th = R.var('x'), R.var('u'), R.var('b'), R.var('th')
    diff = R.sub(R.mul(R.pow(R.add(x, R.mul(th, u)), q), b), R.mul(R.pow(x, q), b))
    check(f"control p={p}, x^{q} b is NOT well defined (detected)", not R.is_zero(diff))

nf = sum(1 for _, ok in results if not ok)
print(f"SUMMARY part1a: {len(results) - nf}/{len(results)} PASS, {nf} FAIL")
