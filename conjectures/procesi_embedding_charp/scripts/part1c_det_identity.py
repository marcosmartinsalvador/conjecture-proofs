"""Part 1c: for a generic 3x3 matrix E and scalar c over Z[E_ij, c]:
det(E + c I) - det(E) lies in the ideal (c*E_ij for all i,j ; c^2).
Check: expand; every monomial of the difference is divisible by c^2, or by c*E_ij for some (i,j).
(A monomial c^1 * (constant) would be the only obstruction.)  Also n = 4, 5 for good measure.
"""
import sympy as sp

results = []


def check(name, ok):
    results.append((name, ok))
    print(("PASS" if ok else "FAIL") + "  " + name)


c = sp.Symbol('c')
for n in [3, 4, 5]:
    Es = sp.symbols(f'e0:{n*n}')
    E = sp.Matrix(n, n, Es)
    diff = sp.expand((E + c * sp.eye(n)).det(method='berkowitz') - E.det(method='berkowitz'))
    poly = sp.Poly(diff, c, *Es)
    bad = []
    for mon, coeff in poly.terms():
        dc = mon[0]
        de = sum(mon[1:])
        if dc >= 2:
            continue
        if dc == 1 and de >= 1:
            continue
        bad.append((mon, coeff))
    print(f"  n={n}: difference has {len(poly.terms())} monomials; offending monomials: {bad}")
    check(f"n={n}: det(E + cI) - det(E) in ideal (c*E_ij, c^2)", not bad)
    # also: the c-linear part is c * (sum of principal (n-1)-minors), c^n coefficient 1
    lin = sp.expand(diff.coeff(c, 1))
    minors = sum(E.minor_submatrix(i, i).det(method='berkowitz') for i in range(n))
    check(f"n={n}: coefficient of c is the sum of principal (n-1)-minors", sp.expand(lin - minors) == 0)

nf = sum(1 for _, ok in results if not ok)
print(f"SUMMARY part1c: {len(results) - nf}/{len(results)} PASS, {nf} FAIL")
