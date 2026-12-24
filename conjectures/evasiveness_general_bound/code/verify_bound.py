# Self-contained computer check for the 3/8 bound (case 3 on k = 4p + 1 + r' points).
#
# World: a point v, four groups V1..V4 of p points, a set R' of r' points (r' >= 2, p >= r' + 3).
# A world graph G_S is a union of whole classes of pairs; the 20 classes ("variables") are
#   s_i = v--V_i, c_i = inside V_i, t_i = R'--V_i, b_ij = V_i--V_j, u = v--R', w = inside R'.
# f(S) = h(G_S).  This script shows that no 0/1 function f on the 2^20 states satisfies
#   (F) f = 1 if G_S has a point joined to all others, f = 0 if G_S has an isolated point;
#   (M) f monotone;  (Y) f invariant under permuting V1..V4 (it is a graph property);
#   (E) f(S) <= f(R(S)) for the four relabellings below and all their conjugates;
#   (T) every test: for an interval [A, B] of free weight >= THR (6 for the theorem) whose free classes are insides and
#       blocks only, and every sigma in S_4 fixing A and B: if f(A) = 0 and f(B) = 1 then
#       sum over unions U of sigma-orbits of free classes of (-1)^|U| [f(A u U) = 0] = 0.
# Usage: python3 verify_bound.py [THR] [time limit]   (needs numpy and ortools; THR defaults to 6)
import itertools, sys, time, os
import numpy as np
from ortools.sat.python import cp_model
t0 = time.time()
THR = float(sys.argv[1]) if len(sys.argv) > 1 else 6.0
TL = float(sys.argv[2]) if len(sys.argv) > 2 else 600
G = range(4)
PAIRS = list(itertools.combinations(G, 2))
VARS = ([('s', i) for i in G] + [('c', i) for i in G] + [('t', i) for i in G]
        + [('b', e) for e in PAIRS] + [('u', None), ('w', None)])
NV = len(VARS); IDX = {x: j for j, x in enumerate(VARS)}
def B(i, j): return IDX[('b', (min(i, j), max(i, j)))]
# types: 0 = v, 1 = R', 2..5 = V1..V4
def cls(a, b):
    """class of a pair of points of types a and b (a may equal b), or None if impossible"""
    if a > b: a, b = b, a
    if a == b: return None if a == 0 else (IDX[('w', None)] if a == 1 else IDX[('c', a - 2)])
    if a == 0: return IDX[('u', None)] if b == 1 else IDX[('s', b - 2)]
    if a == 1: return IDX[('t', b - 2)]
    return B(a - 2, b - 2)
TYPE_OF = {}
for a in range(6):
    for b in range(a, 6):
        c = cls(a, b)
        if c is not None: TYPE_OF[c] = (a, b)
# ---- the four relabellings: counts n[a][b] of type-a points sent to type b, as functions of (p, r) ----
PAT = {
 'P0':  {(0, 0): '1', (1, 2): 'r', (2, 5): 'p', (3, 3): 'p', (4, 4): 'p', (5, 1): 'r', (5, 2): 'p-r'},
 'P5':  {(0, 4): '1', (1, 5): 'r', (2, 3): 'p', (3, 2): 'p', (4, 1): 'r', (4, 5): 'p-r', (5, 0): '1', (5, 4): 'p-1'},
 'P9':  {(0, 2): '1', (1, 3): 'r', (2, 4): 'p', (3, 0): '1', (3, 1): 'r', (3, 3): 'p-r-1', (4, 2): 'p-1', (4, 3): '1', (5, 5): 'p'},
 'P10': {(0, 3): '1', (1, 3): 'r', (2, 5): 'p', (3, 2): 'p', (4, 4): 'p', (5, 0): '1', (5, 1): 'r', (5, 3): 'p-r-1'},
}
def size(a, p, r): return 1 if a == 0 else (r if a == 1 else p)
for name, P in PAT.items():   # row and column sums are the type sizes, and every cell is >= 1, for many (p, r)
    for p, r in [(5, 2), (8, 3), (47, 3), (101, 7), (1009, 20), (10 ** 6, 999)]:
        n = {k: eval(v, {}, {'p': p, 'r': r}) for k, v in P.items()}
        assert all(x >= 1 for x in n.values()), name
        for a in range(6):
            assert sum(x for (i, j), x in n.items() if i == a) == size(a, p, r), (name, 'row', a)
            assert sum(x for (i, j), x in n.items() if j == a) == size(a, p, r), (name, 'col', a)
# a cell "1" holds exactly one point; every other cell holds >= 2 points when r >= 2 and p >= r + 3
def roundup(P):
    Z = {k for k in P}; two = {k for k, v in P.items() if v != '1'}
    R = []
    for x in range(NV):
        A, Bt = TYPE_OF[x]; T = 0
        for (a, a2) in Z:
            if a != A: continue
            for (b, b2) in Z:
                if b != Bt: continue
                if A == Bt and a2 == b2 and (A, a2) not in two: continue   # needs two points sent A -> a2
                c = cls(a2, b2)
                if c is None: continue          # two points cannot both go to v
                T |= 1 << c
        R.append(T)
    return R
def conj(P, g):   # relabel the groups by g
    perm = [0, 1] + [2 + g[i] for i in G]
    return {(perm[a], perm[b]): v for (a, b), v in P.items()}
SYM = list(itertools.permutations(G))
def var_img(g):
    out = []
    for (k, i) in VARS:
        if k in 'sct': out.append(IDX[(k, g[i])])
        elif k == 'b': out.append(B(g[i[0]], g[i[1]]))
        else: out.append(IDX[(k, None)])
    return out
PIM = [var_img(g) for g in SYM]
allS = np.arange(1 << NV, dtype=np.int64)
def apply(pi, S):
    T = np.zeros_like(S)
    for j in range(NV): T |= ((S >> j) & 1) << pi[j]
    return T
IMS = [apply(pi, allS) for pi in PIM]
REPS, CLS = np.unique(np.minimum.reduce(IMS), return_inverse=True); N = len(REPS)
print(N, 'classes of world states under S_4', flush=True)
def has(S, x): return S >> IDX[x] & 1
def dominating(S):
    if all(has(S, ('s', i)) for i in G) and has(S, ('u', None)): return True                       # v
    if all(has(S, ('t', i)) for i in G) and has(S, ('u', None)) and has(S, ('w', None)): return True  # a point of R'
    return any(has(S, ('s', i)) and has(S, ('c', i)) and has(S, ('t', i)) and all(S >> B(i, j) & 1 for j in G if j != i) for i in G)
def isolated(S):
    if not any(has(S, ('s', i)) for i in G) and not has(S, ('u', None)): return True
    if not any(has(S, ('t', i)) for i in G) and not has(S, ('u', None)) and not has(S, ('w', None)): return True
    return any(not has(S, ('s', i)) and not has(S, ('c', i)) and not has(S, ('t', i)) and not any(S >> B(i, j) & 1 for j in G if j != i) for i in G)
M = cp_model.CpModel(); F = [M.NewBoolVar('f%d' % n) for n in range(N)]
imp = set(); nfix = 0
for n in range(N):
    r = int(REPS[n]); d, z = dominating(r), isolated(r)
    assert not (d and z)
    if d: M.Add(F[n] == 1); nfix += 1
    if z: M.Add(F[n] == 0); nfix += 1
    for j in range(NV):
        if not r >> j & 1: imp.add((n, int(CLS[r | 1 << j])))
REPS64 = REPS.astype(np.int64)
USE = [x for x in os.environ.get('PATS', 'P0,P5,P9,P10').split(',') if x in PAT]   # control: PATS=none
maps = {tuple(roundup(conj(PAT[x], g))) for x in USE for g in SYM}
for R in maps:
    T = np.zeros(N, dtype=np.int64)
    for j in range(NV):
        if R[j]: T |= np.where((REPS64 >> j) & 1 == 1, R[j], 0)
    c = CLS[T]
    for n in np.nonzero((T & REPS64) != REPS64)[0]: imp.add((int(n), int(c[n])))
for (a, b) in imp:
    if a != b: M.AddImplication(F[a], F[b])
print('fixed', nfix, 'implications (monotone + relabellings)', len(imp), 'from', len(maps), 'maps', round(time.time() - t0, 1), 's', flush=True)
# ---- tests ----
FREE = [IDX[('c', i)] for i in G] + [IDX[('b', e)] for e in PAIRS]
BACK = [j for j in range(NV) if j not in FREE]
WT = {IDX[('c', i)]: 0.5 for i in G}; WT.update({IDX[('b', e)]: 1.0 for e in PAIRS})
pats = [st for st in itertools.product(range(3), repeat=len(FREE)) if sum(WT[j] for j, s in zip(FREE, st) if s == 1) >= THR - 1e-9]
keys = set()
for bg in itertools.product((0, 1), repeat=len(BACK)):
    base = sum(1 << j for j, x in zip(BACK, bg) if x)
    A = np.array([base | sum(1 << j for j, s in zip(FREE, st) if s == 0) for st in pats], dtype=np.int64)
    Bm = A | np.array([sum(1 << j for j, s in zip(FREE, st) if s == 1) for st in pats], dtype=np.int64)
    kk = np.minimum.reduce([(apply(pi, A) << NV) | apply(pi, Bm) for pi in PIM])
    keys.update(np.unique(kk).tolist())
ntest = 0
for key in sorted(keys):
    A = key >> NV; Bm = key & ((1 << NV) - 1); D = Bm & ~A
    for pi in PIM:
        if int(apply(pi, np.array([A]))[0]) != A or int(apply(pi, np.array([Bm]))[0]) != Bm: continue
        orbs = []; done = 0
        for j in range(NV):
            if D >> j & 1 and not done >> j & 1:
                o = 0; x = j
                while not o >> x & 1: o |= 1 << x; x = pi[x]
                done |= o; orbs.append(o)
        ms = np.array([A], dtype=np.int64); sg = np.array([1], dtype=np.int64)
        for o in orbs: ms = np.concatenate([ms, ms | o]); sg = np.concatenate([sg, -sg])
        cl = CLS[ms]; u, inv = np.unique(cl, return_inverse=True)
        co = np.bincount(inv, weights=sg).astype(np.int64)
        # sum_U (-1)^|U| (1 - f(A u U)) = sum(co) - sum co_k f_k = 0
        M.Add(int(co.sum()) - sum(int(c) * F[int(k)] for k, c in zip(u, co) if c) == 0).OnlyEnforceIf([F[int(CLS[A])].Not(), F[int(CLS[Bm])]])
        ntest += 1
print(len(keys), 'intervals up to S_4,', ntest, 'tests, weight >=', THR, round(time.time() - t0, 1), 's', flush=True)
sol = cp_model.CpSolver(); sol.parameters.num_workers = os.cpu_count(); sol.parameters.max_time_in_seconds = TL
st = sol.Solve(M)
print('RESULT', sol.StatusName(st), round(time.time() - t0, 1), 's')
