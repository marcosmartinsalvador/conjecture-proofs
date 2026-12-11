"""Part 1b: all unital ring homs rho : R' = F_2 x F_2[theta]/(theta^2) -> M_3(B),
compatible with N'(xbar, b) = x^2 b (degree 3).  Claim: every compatible rho has T = rho(0,theta) = 0.

Modes:
 * naive   : B = F_2, all 2^9 x 2^9 pairs (E,T) checked directly against E^2=E, T^2=0, ET=TE=0.
 * full    : all idempotents E in M_3(B) (2^(9d) candidates), then all T in the F_2-linear
             solution space of ET = TE = 0 (exact, no reduction), filtered by T^2 = 0.
 * reduced : local B only; E = diag(1^r, 0^(3-r)) (every idempotent matrix over a local ring is
             conjugate to one of these, and conjugation preserves all conditions), T as in 'full'.
For F_2[y]/(y^3) and F_2[y,z]/(y^2,z^2), E = 0 would need 2^27 resp. 2^36 T's; there compatibility already fails at
r = (0,1,0) (det(I - E) = 1 != 0 = rho(N(r).1)) independently of T, so those T are not enumerated
and the hom count for that E is not reported.
"""
import sys
import time
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from repcount import *

results = []


def check(name, ok):
    results.append((name, ok))
    print(("PASS" if ok else "FAIL") + "  " + name, flush=True)


n, q = 3, 2


def report(label, st):
    print(f"  [{label}] homs={st['homs']}  compatible={st['compat']}  compatible&T!=0={st['compat_Tnonzero']}  "
          f"injective={st['inj']}  injective&compatible={st['inj_compat']}  injective&NOT compatible={st['inj_noncompat']}")
    for E, k in st['skipped_E']:
        print(f"    (E with rank-pattern diag {[int(E[i,i,0]) for i in range(n)]} skipped: T-space dim {k} over F_p; "
              f"compatibility fails there independently of T)")
    for E, T in st['examples']:
        print("    COUNTEREXAMPLE E=", E.tolist(), " T=", T.tolist())


# ---- naive F_2 ----
t0 = time.time()
B = F2()
allm = np.array([[(v >> i) & 1 for i in range(9)] for v in range(512)], dtype=np.int64).reshape(512, 3, 3, 1)
EE = np.repeat(allm, 512, axis=0)
TT = np.tile(allm, (512, 1, 1, 1))
cond = (np.all(matmul(B, EE, EE) == EE, axis=(1, 2, 3)) & np.all(matmul(B, TT, TT) == 0, axis=(1, 2, 3))
        & np.all(matmul(B, EE, TT) == 0, axis=(1, 2, 3)) & np.all(matmul(B, TT, EE) == 0, axis=(1, 2, 3)))
EE, TT = EE[cond], TT[cond]
cm = compat_mask(B, n, q, EE, TT)
inj = injective_mask(B, n, EE, TT)
Tnz = np.any(TT != 0, axis=(1, 2, 3))
st_naive = dict(homs=len(EE), compat=int(cm.sum()), compat_Tnonzero=int((cm & Tnz).sum()), inj=int(inj.sum()),
                inj_compat=int((inj & cm).sum()), inj_noncompat=int((inj & ~cm).sum()), examples=[], skipped_E=[])
print(f"B = F_2, naive enumeration of all 262144 pairs ({time.time()-t0:.1f}s)")
report("naive", st_naive)
check("F_2 naive: no compatible hom with T != 0", st_naive['compat_Tnonzero'] == 0)
check("F_2 naive: some injective hom is not compatible", st_naive['inj_noncompat'] > 0)

summary_rows = [("F_2", "naive", st_naive)]

# ---- full idempotent enumeration ----
for B in [F2(), F4(), F2xF2(), poly_alg("F_2[y]/(y^2)", 2, 2)]:
    t0 = time.time()
    Es = all_idempotents(B, n)
    st = new_stats()
    for E in Es:
        process_E(B, n, q, E, st)
    print(f"B = {B.name}, full: {len(Es)} idempotents ({time.time()-t0:.1f}s)")
    report("full", st)
    check(f"{B.name} full: no compatible hom with T != 0", st['compat_Tnonzero'] == 0)
    check(f"{B.name} full: some injective hom is not compatible", st['inj_noncompat'] > 0)
    summary_rows.append((B.name, "full", st))
    if B.name == "F_2":
        check("F_2: full-mode counts agree with naive counts",
              all(st[k] == st_naive[k] for k in ['homs', 'compat', 'compat_Tnonzero', 'inj', 'inj_noncompat']))

# ---- reduced (diagonal E) for local B ----
for B, skip in [(F2(), None), (F4(), None), (poly_alg("F_2[y]/(y^2)", 2, 2), None),
                (poly_alg("F_2[y]/(y^3)", 2, 3), 1 << 22), (F2yz(), 1 << 22)]:
    t0 = time.time()
    st = new_stats()
    for E in diag_idempotents(B, n):
        process_E(B, n, q, E, st, skip_if_T_independent_fail_and_kernel_bigger_than=skip)
    print(f"B = {B.name}, reduced (E diagonal) ({time.time()-t0:.1f}s)")
    report("reduced", st)
    check(f"{B.name} reduced: no compatible hom with T != 0", st['compat_Tnonzero'] == 0)
    check(f"{B.name} reduced: some injective hom is not compatible", st['inj_noncompat'] > 0)
    summary_rows.append((B.name, "reduced", st))

# ---- the explicit example ----
B = F2()
E = np.zeros((3, 3, 1), dtype=np.int64); E[0, 0, 0] = 1
T = np.zeros((3, 3, 1), dtype=np.int64); T[1, 2, 0] = 1
ishom = (np.array_equal(matmul(B, E[None], E[None])[0], E) and not matmul(B, T[None], T[None]).any()
         and not matmul(B, E[None], T[None]).any() and not matmul(B, T[None], E[None]).any())
check("example (x,a+b th) -> [[x,0,0],[0,a,b],[0,0,a]] is a ring hom", ishom)
check("example is injective", bool(injective_mask(B, 3, E[None], T[None])[0]))
fails = failing_elements(B, 3, q, E, T)
print("  example: compatibility fails at r = (x,a,b) in", fails)
check("example is NOT compatible", len(fails) > 0)

print("\nTABLE  B | mode | homs | compatible | compatible with T!=0 | injective not compatible")
for name, mode, st in summary_rows:
    extra = " (E=0 homs not counted)" if st['skipped_E'] else ""
    print(f"TABLE  {name} | {mode} | {st['homs']}{extra} | {st['compat']} | {st['compat_Tnonzero']} | {st['inj_noncompat']}")
nf = sum(1 for _, ok in results if not ok)
print(f"SUMMARY part1b: {len(results) - nf}/{len(results)} PASS, {nf} FAIL")
