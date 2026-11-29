# Second review, test T1: Theorem A straight from the two definitions, going round every
# cited theorem (C1 to C10) and round the proof.
#
#   left side : the number of points of the open tilted Richardson variety over F_p,
#               counted flag by flag from the rank conditions of Gao-Gao-Gao,
#               arXiv:2602.05326v2, Definition 4.1 (label def:main);
#   right side: the path sum of their Conjecture 6.23, read off the tilted Bruhat
#               interval graph (Definition 2.16 for the interval and its order),
#               evaluated at q = p, for several reflection orderings.
#
# Nothing here is shared with the programs in ../ or ../independent/. Standard library only.
# usage: python3 rv2_points.py n p [max_orderings]
import sys, itertools, random
from collections import deque

n = int(sys.argv[1]); p = int(sys.argv[2])
max_orders = int(sys.argv[3]) if len(sys.argv) > 3 else 16
perms = list(itertools.permutations(range(1, n + 1)))

# ----------------------------------------------------------------------------------
# 1. all complete flags of F_p^n, one matrix per flag (column echelon form: in column k
#    the pivot is the lowest non-zero entry, entries below it and to its right are 0)
# ----------------------------------------------------------------------------------
def flags():
    for w in perms:                                  # pivot of column k in row w[k]
        free = [(i, k) for k in range(n) for i in range(1, w[k]) if i not in w[:k]]
        for vals in itertools.product(range(p), repeat=len(free)):
            M = [[0] * n for _ in range(n)]
            for k in range(n): M[w[k] - 1][k] = 1
            for (i, k), x in zip(free, vals): M[i - 1][k] = x
            yield M

def rank_mod(rows):                                   # rank of a small matrix over F_p
    rows = [r[:] for r in rows]; rk = 0
    ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = None
        for i in range(rk, len(rows)):
            if rows[i][c] % p: piv = i; break
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p)
        for i in range(rk + 1, len(rows)):
            f = rows[i][c] * inv % p
            if f:
                ri = rows[i]; rr = rows[rk]
                for j in range(c, ncol): ri[j] = (ri[j] - f * rr[j]) % p
        rk += 1
    return rk

def cyc(a, L):                                        # the cyclic interval a, a+1, ... of size L
    return [((a - 1 + t) % n) + 1 for t in range(L)]

# signature of a flag: for k = 1..n-1 and every cyclic interval S, the rank of rows S of
# the first k columns
keys = [(k, a, L) for k in range(1, n) for a in range(1, n + 1) for L in range(1, n)]
sig_count = {}
nflags = 0
for M in flags():
    nflags += 1
    s = tuple(rank_mod([M[i - 1][:k] for i in cyc(a, L)]) for (k, a, L) in keys)
    sig_count[s] = sig_count.get(s, 0) + 1
expected = 1
for m in range(1, n + 1): expected *= sum(p ** t for t in range(m))
assert nflags == expected, (nflags, expected)
sigs = list(sig_count); mult = [sig_count[s] for s in sigs]
pos = {key: idx for idx, key in enumerate(keys)}

# ----------------------------------------------------------------------------------
# 2. shifted Gale order, and the point count of T°_{u,v,a} from Definition 4.1
# ----------------------------------------------------------------------------------
def gale_le(A, B, r):
    kf = lambda x: (x - r) % n
    return all(kf(x) <= kf(y) for x, y in zip(sorted(A, key=kf), sorted(B, key=kf)))

def cond_set(k, A, B, r):
    """indices of the signatures that satisfy, for this k and a_k = r, all the rank
       equalities of Definition 4.1:  rank_[r,i)(F_k) = #(A & [r,i)),  rank_[i,r)(F_k) = #(B & [i,r))"""
    ok = set()
    A = set(A); B = set(B)
    need = []
    for i in range(1, n + 1):
        L1 = (i - r) % n                              # [r,i)_c has (i-r) mod n elements
        if L1: need.append((pos[(k, r, L1)], len(A & set(cyc(r, L1)))))
        L2 = (r - i) % n                              # [i,r)_c
        if L2: need.append((pos[(k, i, L2)], len(B & set(cyc(i, L2)))))
    for idx, s in enumerate(sigs):
        if all(s[j] == val for j, val in need): ok.add(idx)
    return frozenset(ok)

cache = {}
def cs(k, A, B, r):
    key = (k, frozenset(A), frozenset(B), r)
    if key not in cache: cache[key] = cond_set(k, A, B, r)
    return cache[key]

def point_counts(u, v):
    """the set of values of #T°_{u,v,a}(F_p) over the sequences a with u <=_a v, using for each
       k the smallest and the largest admissible a_k (they are independent conditions)"""
    per_k = []
    for k in range(1, n):
        good = [r for r in range(1, n + 1) if gale_le(u[:k], v[:k], r)]
        assert good                                   # Lemma 3.9: some r always works
        per_k.append(sorted({cs(k, u[:k], v[:k], r) for r in good}, key=len))
    vals = set()
    for choice in itertools.product(*per_k):
        common = set(choice[0])
        for c in choice[1:]: common &= c
        vals.add(sum(mult[i] for i in common))
    return vals

# ----------------------------------------------------------------------------------
# 3. the quantum Bruhat graph, the tilted interval and the path sum of Conjecture 6.23
# ----------------------------------------------------------------------------------
def swap(w, i, j):
    w = list(w); w[i], w[j] = w[j], w[i]; return tuple(w)
def inv(w): return sum(1 for i in range(n) for j in range(i + 1, n) if w[i] > w[j])
def qbg_out(w):
    lw = inv(w); out = []
    for i in range(n):
        for j in range(i + 1, n):
            x = swap(w, i, j); lx = inv(x)
            if lx == lw + 1 or lx == lw + 1 - 2 * (j - i): out.append(x)   # <2rho, beta^vee> = 2(j-i)
    return out
dist = {}
for x in perms:
    d = {x: 0}; dq = deque([x])
    while dq:
        w = dq.popleft()
        for y in qbg_out(w):
            if y not in d: d[y] = d[w] + 1; dq.append(y)
    dist[x] = d

roots = [(i, j) for i in range(n) for j in range(i + 1, n)]
def is_reflection_ordering(order):
    rk = {b: t for t, b in enumerate(order)}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a, b, c = rk[(i, j)], rk[(i, k)], rk[(j, k)]
                if not (a < b < c or c < b < a): return False
    return True
if n <= 4:
    orders = [o for o in itertools.permutations(roots) if is_reflection_ordering(o)]
else:                                                 # a sample: lexicographic, its reverse, random ones
    random.seed(7)
    orders = [tuple(roots), tuple(reversed(roots))]
    tries = 0
    while len(orders) < max_orders and tries < 20000:  # random reduced words of w0 (Lemma 2.3)
        tries += 1
        w = list(range(1, n + 1)); word = []
        while inv(w) < n * (n - 1) // 2:
            k = random.choice([t for t in range(n - 1) if w[t] < w[t + 1]])
            w[k], w[k + 1] = w[k + 1], w[k]; word.append(k)
        cur = list(range(n)); seq = []                # gamma_j = s_{i_1}...s_{i_{j-1}}(alpha_{i_j})
        for k in word:
            seq.append(tuple(sorted((cur[k], cur[k + 1]))))
            cur[k], cur[k + 1] = cur[k + 1], cur[k]
        seq = tuple(seq)
        if is_reflection_ordering(seq) and seq not in orders: orders.append(seq)
orders = orders[:max_orders]
assert all(is_reflection_ordering(o) for o in orders)

def path_value(u, v, order):
    """sum over the gamma-increasing directed paths P from u to v of the tilted Bruhat interval
       graph of q^{(l(u,v)-l(P))/2} (q-1)^{l(P)} at q = p"""
    du = dist[u]; L = du[v]
    inside = {w for w in perms if du[w] + dist[w][v] == L}
    def prec(x, y): return x != y and du[x] + dist[x][y] + dist[y][v] == L
    state = {u: {0: 1}}
    for (i, j) in order:
        add = {}
        for w, cnt in state.items():
            x = swap(w, i, j)
            if x in inside and prec(w, x):
                t = add.setdefault(x, {})
                for m, c in cnt.items(): t[m + 1] = t.get(m + 1, 0) + c
        for x, cnt in add.items():
            t = state.setdefault(x, {})
            for m, c in cnt.items(): t[m] = t.get(m, 0) + c
    total = 0
    for m, c in state.get(v, {}).items():
        assert (L - m) % 2 == 0 and L >= m
        total += c * p ** ((L - m) // 2) * (p - 1) ** m
    return total

bad = 0; a_dep = 0; order_dep = 0; pairs = 0
for u in perms:
    for v in perms:
        pairs += 1
        pc = point_counts(u, v)
        if len(pc) != 1: a_dep += 1
        pv = {path_value(u, v, o) for o in orders}
        if len(pv) != 1: order_dep += 1
        if pc != pv:
            bad += 1
            if bad <= 5: print('MISMATCH', u, v, 'points', sorted(pc), 'paths', sorted(pv))
print('n=%d p=%d flags=%d strata=%d pairs=%d orderings=%d : mismatches=%d  count depends on a: %d  path sum depends on ordering: %d'
      % (n, p, nflags, len(sigs), pairs, len(orders), bad, a_dep, order_dep))
