# Checks that involve ALL reflection orders (type A_{n-1}).   usage: python3 lemmas.py n [max_orders]
#  L1  the weight formula in the form used in PROOF: if u[k] <=_r v[k] then d_k(u,v) = #(v[k] below r) - #(u[k] below r)
#  L2  the weight of an edge of the tilted Bruhat graph is at least the quantum Bruhat graph weight of its ends
#  IND the sum over increasing paths of minimal weight is the same for every reflection order,
#      while the sum over increasing paths of all weights is not (so the restriction to minimal weight matters)
# Loads tilt.py from the same directory.
import sys, itertools, random
import importlib.util, os
spec = importlib.util.spec_from_file_location('tilt', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tilt.py'))
n = int(sys.argv[1]); maxo = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
perms = T.perms
# --- all reflection orders = inversion sequences of reduced words of w0 ---
def reflection_orders():
    w0 = tuple(range(n, 0, -1)); res = []
    def rec(w, seq):
        if w == w0: res.append(tuple(seq)); return
        for i in range(n - 1):
            if w[i] < w[i + 1]:
                # right-multiplying by s_i: new inversion is the pair of VALUES (w[i], w[i+1]); as a root e_a - e_b with a<b
                w2 = list(w); w2[i], w2[i + 1] = w2[i + 1], w2[i]
                rec(tuple(w2), seq + [(w[i] - 1, w[i + 1] - 1)])
    rec(tuple(range(1, n + 1)), [])
    return res
orders = reflection_orders()
print('n=%d reflection orders: %d' % (n, len(orders)))
def is_reflection_order(o):
    pos = {r: k for k, r in enumerate(o)}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a, b, c = pos[(i, j)], pos[(i, k)], pos[(j, k)]
                if not (a < b < c or c < b < a): return False
    return True
assert all(is_reflection_order(o) for o in orders)
random.seed(1)
if len(orders) > maxo: orders = random.sample(orders, maxo)
# --- L2: every TBG edge weight >= QBG weight ; L1: depth formula ---
key = T.key
bad1 = bad2 = 0
QB = {u: T.qbg_from(u) for u in perms}
for u in perms:
    dist, wt = QB[u]
    for i in range(n):
        for j in range(i + 1, n):
            x = T.mul_t(u, i, j)
            ew = [0] * (n - 1)
            if u[i] > u[j]:
                for k in range(i, j): ew[k] = 1
            if any(wt[x][k] > ew[k] for k in range(n - 1)): bad2 += 1
    for v in perms:
        for k in range(1, n):
            for r in range(1, n + 1):
                if T.gale_le(u[:k], v[:k], r):
                    val = sum(1 for x in v[:k] if x < r) - sum(1 for x in u[:k] if x < r)
                    if val != wt[v][k - 1]: bad1 += 1
print('L1 (depth formula) failures:', bad1, '  L2 (edge weight >= QBG weight) failures:', bad2)
# --- IND: min-weight increasing path polynomial is independent of the reflection order; also test full weighted independence ---
def full(u, order):
    states = {(u, tuple([0] * (n - 1))): {0: 1}}
    for (i, j) in order:
        new = {}
        for (w, d), cnt in states.items():
            x = T.mul_t(w, i, j)
            if w[i] < w[j]: d2 = d
            else:
                d2 = list(d)
                for k in range(i, j): d2[k] += 1
                d2 = tuple(d2)
            tgt = new.setdefault((x, d2), {})
            for L, c in cnt.items(): tgt[L + 1] = tgt.get(L + 1, 0) + c
        for k_, cnt in new.items():
            tgt = states.setdefault(k_, {})
            for L, c in cnt.items(): tgt[L] = tgt.get(L, 0) + c
    return states
ind_min = ind_full = 0
us = perms if n <= 4 else random.sample(perms, 30)
for u in us:
    dist, wt = QB[u]
    ref = None; reff = None
    for o in orders:
        st = full(u, o)
        mn = {v: tuple(sorted(st.get((v, wt[v]), {}).items())) for v in perms}
        fl = {k: tuple(sorted(c.items())) for k, c in st.items()}
        if ref is None: ref, reff = mn, fl
        else:
            if mn != ref: ind_min += 1
            if fl != reff: ind_full += 1
print('IND: orders tested %d, start points %d; min-weight part differs: %d ; full weighted series differs: %d' % (len(orders), len(us), ind_min, ind_full))
# --- DBG: Schremmer's double Bruhat graph (arXiv:2306.05933v2, Section "Double Bruhat graph"): the edge w -> w t carries
#     an integer m >= 0 (up) or m >= 1 (down) and has weight m * coroot.  His invariance corollary (cor:reflectionOrderInvariance)
#     says the number of increasing paths of given weight and length does not depend on the reflection order.
#     Tested here for all weights that are <= CAP in every coordinate. ---
CAP = 2
def dbg(u, order):
    states = {(u, tuple([0] * (n - 1))): {0: 1}}
    for (i, j) in order:
        new = {}
        for (w, d), cnt in states.items():
            x = T.mul_t(w, i, j)
            m = 0 if w[i] < w[j] else 1
            while True:
                d2 = list(d)
                for k in range(i, j): d2[k] += m
                if any(c > CAP for c in d2): break
                tgt = new.setdefault((x, tuple(d2)), {})
                for L, c in cnt.items(): tgt[L + 1] = tgt.get(L + 1, 0) + c
                m += 1
        for k_, cnt in new.items():
            tgt = states.setdefault(k_, {})
            for L, c in cnt.items(): tgt[L] = tgt.get(L, 0) + c
    return {k: tuple(sorted(c.items())) for k, c in states.items()}
ind_dbg = 0
for u in us:
    ref = None
    for o in orders:
        st = dbg(u, o)
        if ref is None: ref = st
        elif st != ref: ind_dbg += 1
print('DBG: double Bruhat graph, weights up to %d in each coordinate: counts differ between reflection orders: %d' % (CAP, ind_dbg))
