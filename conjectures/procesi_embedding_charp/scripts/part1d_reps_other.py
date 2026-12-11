"""Part 1d: the analogue of 1b for
  (i)  p = 3: R' = F_3 x F_3[theta]/(theta^2), N' = x^3 b (degree 4), reps in M_4(F_3);
  (ii) p = 2: R' = F_2 x F_2[theta]/(theta^2), N' = x^4 b (degree 5), reps in M_5(F_2).
E reduced by conjugation to diag(1^r, 0^(n-r)) (B a field); T ranges over ALL solutions of
ET = TE = 0 (the lower-right (n-r)x(n-r) block) with T^2 = 0, enumerated exhaustively,
including E = 0 (3^16 resp. 2^25 candidates).
Claim: every compatible hom has T = 0.
"""
import sys
import time
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from repcount import *

results = []


def check(name, ok):
    results.append((name, ok))
    print(("PASS" if ok else "FAIL") + "  " + name, flush=True)


rows = []
for B, n in [(F3(), 4), (F2(), 5)]:
    q = n - 1
    t0 = time.time()
    st = new_stats()
    for E in diag_idempotents(B, n):
        s0 = dict(st)
        process_E(B, n, q, E, st)
        print(f"  {B.name} n={n} E=diag{[int(E[i,i,0]) for i in range(n)]}: homs so far {st['homs']}, "
              f"compatible {st['compat']} ({time.time()-t0:.1f}s)", flush=True)
    print(f"B = {B.name}, M_{n}, norm x^{q} b:  homs={st['homs']} compatible={st['compat']} "
          f"compatible&T!=0={st['compat_Tnonzero']} injective={st['inj']} injective&NOT compatible={st['inj_noncompat']}")
    for E, T in st['examples']:
        print("    COUNTEREXAMPLE E=", E.tolist(), " T=", T.tolist())
    check(f"p={B.p}, n={n}: no compatible hom with T != 0", st['compat_Tnonzero'] == 0)
    check(f"p={B.p}, n={n}: some injective hom is not compatible", st['inj_noncompat'] > 0)
    rows.append((B.name, n, st))

print("\nTABLE  B | n | homs (E diagonal) | compatible | compatible with T!=0 | injective not compatible")
for name, n, st in rows:
    print(f"TABLE  {name} | {n} | {st['homs']} | {st['compat']} | {st['compat_Tnonzero']} | {st['inj_noncompat']}")
nf = sum(1 for _, ok in results if not ok)
print(f"SUMMARY part1d: {len(results) - nf}/{len(results)} PASS, {nf} FAIL")
