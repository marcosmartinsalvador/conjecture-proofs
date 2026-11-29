# Second review, test T3: the statements of Lemmas 1, 2, 6 and 7 of PROOF.md exactly as
# stated (Lemma 7(ii) for every v, not only when k is a descent of v), and the elementary
# fact behind the last clause of C1. Own code, standard library only.
# usage: python3 rv2_lemmas.py n [number_of_random_sequences_a]
import sys, itertools, random
from collections import deque
n = int(sys.argv[1])
perms = list(itertools.permutations(range(1, n + 1)))
roots = [(i, j) for i in range(n) for j in range(i + 1, n)]
def swap(w, i, j):
    w = list(w); w[i], w[j] = w[j], w[i]; return tuple(w)
def inv(w): return sum(1 for i in range(n) for j in range(i + 1, n) if w[i] > w[j])
def bfs(x):
    d = {x: 0}; wt = {x: (0,) * (n - 1)}; dq = deque([x]); fail = 0
    while dq:
        w = dq.popleft(); lw = inv(w)
        for (i, j) in roots:
            y = swap(w, i, j); ly = inv(y)
            if ly == lw + 1: e = wt[w]
            elif ly == lw + 1 - 2 * (j - i): e = tuple(c + (1 if i <= k < j else 0) for k, c in enumerate(wt[w]))
            else: continue
            if y not in d: d[y] = d[w] + 1; wt[y] = e; dq.append(y)
    return d, wt
D = {}; W = {}
for x in perms: D[x], W[x] = bfs(x)
f = {}
# C1, last clause: along any path of the quantum Bruhat graph, length = l(end) - l(start) + <2rho, weight>;
# checked on shortest paths: l(u,v) = l(v) - l(u) + 2 * sum of the coordinates' heights
f['C1 length is fixed by weight'] = sum(1 for u in perms for v in perms
        if D[u][v] != inv(v) - inv(u) + 2 * sum(W[u][v]))
# Lemma 1
def edge_wt(w, i, j): return tuple((1 if (w[i] > w[j] and i <= k < j) else 0) for k in range(n - 1))
f['Lemma 1'] = sum(1 for w in perms for (i, j) in roots if W[w][swap(w, i, j)] != edge_wt(w, i, j))
# Lemma 2 on random paths of the tilted Bruhat graph
random.seed(5); bad2 = 0; mins = 0
for _ in range(20000 if n <= 4 else 60000):
    u = random.choice(perms); r = random.randint(1, 5); path = [u]; wt = [0] * (n - 1)
    for _ in range(r):
        (i, j) = random.choice(roots); w = path[-1]
        e = edge_wt(w, i, j); wt = [a + b for a, b in zip(wt, e)]; path.append(swap(w, i, j))
    v = path[-1]; d = W[u][v]; L = D[u][v]
    ge = all(a >= b for a, b in zip(wt, d))
    def prec(x, y): return D[u][x] + D[x][y] + D[y][v] == L
    cons = all(prec(path[t], path[t + 1]) for t in range(r))
    allp = all(prec(path[s], path[t]) for s in range(r + 1) for t in range(s, r + 1))
    eq = tuple(wt) == d
    if eq: mins += 1
    if not ge or eq != cons or (eq and not allp): bad2 += 1
f['Lemma 2 (%d minimal paths among the random ones)' % mins] = bad2
# orders
def kf(r): return lambda x: (x - r) % n
def gale(A, B, r):
    k = kf(r); return all(k(x) <= k(y) for x, y in zip(sorted(A, key=k), sorted(B, key=k)))
def lesssim(u, v, a):
    return all(gale(u[:k], v[:k], a[k - 1]) and gale(u[:k], v[:k], a[k]) for k in range(1, n))
def la(w, a): return sum(1 for i in range(n) for j in range(i + 1, n) if kf(a[i])(w[i]) > kf(a[i])(w[j]))
seqs = list(itertools.product(range(1, n + 1), repeat=n))
if len(sys.argv) > 2: random.seed(3); seqs = random.sample(seqs, int(sys.argv[2]))
b6i = b6ii = b6iii = b7i = b7ii = bC3 = 0; inst = 0
for a in seqs:
    rel = {(u, v) for u in perms for v in perms if lesssim(u, v, a)}
    for (u, v) in rel:
        if D[u][v] != la(v, a) - la(u, a): bC3 += 1
    for k in range(n - 1):                      # s = s_{k+1} in 1-based numbering
        if a[k] != a[k + 1]: continue
        r = a[k]; K = kf(r)
        alpha = tuple(1 if t == k else 0 for t in range(n - 1))
        def b(w): return (1 if w[k] < r else 0) - (1 if w[k + 1] < r else 0)
        def omega(w): return alpha if w[k] > w[k + 1] else (0,) * (n - 1)
        def desc(w): return K(w[k]) > K(w[k + 1])
        def s_on(d):                            # s d = d - <alpha, d> alpha^vee
            pr = 2 * d[k] - (d[k - 1] if k > 0 else 0) - (d[k + 1] if k + 1 < n - 1 else 0)
            return tuple(c - (pr if t == k else 0) for t, c in enumerate(d)), pr
        for w in perms:
            ws = swap(w, k, k + 1); om = omega(w)
            want = tuple(x - y for x, y in zip(alpha, om)) if desc(w) else tuple(-y for y in om)
            if tuple(b(w) * x for x in alpha) != want: b6iii += 1
            if desc(w):
                if not ((ws, w) in rel and D[ws][w] == 1 and W[ws][w] == omega(ws) and la(ws, a) == la(w, a) - 1): b7i += 1
        for (u, v) in rel:
            inst += 1
            d = W[u][v]; sd, pr = s_on(d)
            if pr != b(v) - b(u): b6i += 1
            us, vs = swap(u, k, k + 1), swap(v, k, k + 1)
            if (us, vs) in rel and W[us][vs] != sd: b6ii += 1
            if desc(u) and (us, vs) not in rel: b7ii += 1
f['C3 rank formula'] = bC3; f['Lemma 6(i)'] = b6i; f['Lemma 6(ii)'] = b6ii; f['Lemma 6(iii)'] = b6iii
f['Lemma 7(i)'] = b7i; f['Lemma 7(ii), every v'] = b7ii
print('n=%d sequences a: %d, instances (a, k, u, v): %d' % (n, len(seqs), inst))
for name, c in f.items(): print('  %6d failures  %s' % (c, name))
