# Step-by-step numerical test of the planned argument (type A_{n-1}).
# usage: python3 steps.py n [max_orders_per_simple_root [number_of_random_sequences_a]]
# (without the optional arguments: all reflection orders with a simple root last, all sequences a)
# Loads tilt.py from the same directory. Every line of output is a count of failures of one step.
import sys, itertools, random, os, importlib.util
n = int(sys.argv[1]); maxo = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
spec = importlib.util.spec_from_file_location('tilt', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tilt.py'))
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
perms = T.perms; mul_t = T.mul_t; lesssim = T.lesssim; des = T.des
ZERO = tuple([0] * (n - 1))

def reflection_orders():
    w0 = tuple(range(n, 0, -1)); res = []
    def rec(w, seq):
        if w == w0: res.append(tuple(seq)); return
        for i in range(n - 1):
            if w[i] < w[i + 1]:
                w2 = list(w); w2[i], w2[i + 1] = w2[i + 1], w2[i]
                rec(tuple(w2), seq + [(w[i] - 1, w[i + 1] - 1)])
    rec(tuple(range(1, n + 1)), [])
    return res
def is_reflection_order(o):
    if sorted(o) != [(i, j) for i in range(n) for j in range(i + 1, n)]: return False
    pos = {r: k for k, r in enumerate(o)}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a, b, c = pos[(i, j)], pos[(i, k)], pos[(j, k)]
                if not (a < b < c or c < b < a): return False
    return True
ORD = reflection_orders()
assert all(is_reflection_order(o) for o in ORD)

def act_root(i, root):          # s_i applied to the root e_a - e_b (0-based a<b), root != alpha_i
    sw = lambda x: i + 1 if x == i else (i if x == i + 1 else x)
    a, b = sw(root[0]), sw(root[1]); assert a < b
    return (a, b)
def act_wt(i, d):               # s_i applied to a coweight sum_k d_k alpha_k^vee
    p = 2 * d[i] - (d[i - 1] if i > 0 else 0) - (d[i + 1] if i < n - 2 else 0)
    d = list(d); d[i] -= p; return tuple(d)
def pair(i, d):                 # <alpha_i, d>
    return 2 * d[i] - (d[i - 1] if i > 0 else 0) - (d[i + 1] if i < n - 2 else 0)
def add(d, e, sign=1): return tuple(x + sign * y for x, y in zip(d, e))
def omega(i, w):                # weight of the edge w -> w s_i in the tilted Bruhat graph
    d = [0] * (n - 1)
    if w[i] > w[i + 1]: d[i] = 1
    return tuple(d)

def series(x, labels):
    """all strictly increasing paths from x using the given list of labels in this order:
       dict (endpoint, weight) -> tuple of (length, count)"""
    states = {(x, ZERO): {0: 1}}
    for (i, j) in labels:
        new = {}
        for (w, d), cnt in states.items():
            y = mul_t(w, i, j)
            if w[i] < w[j]: d2 = d
            else:
                d2 = list(d)
                for k in range(i, j): d2[k] += 1
                d2 = tuple(d2)
            tgt = new.setdefault((y, d2), {})
            for L, c in cnt.items(): tgt[L + 1] = tgt.get(L + 1, 0) + c
        for k_, cnt in new.items():
            tgt = states.setdefault(k_, {})
            for L, c in cnt.items(): tgt[L] = tgt.get(L, 0) + c
    return {k: tuple(sorted(c.items())) for k, c in states.items()}
def zshift(p):                  # multiply a series (tuple of (length,count)) by z
    return tuple((L + 1, c) for L, c in p)
def psum(p, q):
    d = dict(p)
    for L, c in q: d[L] = d.get(L, 0) + c
    return tuple(sorted((L, c) for L, c in d.items() if c))

QB = {u: T.qbg_from(u) for u in perms}
def dist(x, y): return QB[x][0][y]
def wt(x, y): return QB[x][1][y]
def ell_a(w, a):
    return sum(1 for i in range(n) for j in range(i + 1, n) if T.key(a[i])(w[i]) > T.key(a[i])(w[j]))
allseq = list(itertools.product(range(1, n + 1), repeat=n))
random.seed(7)
if len(sys.argv) > 3: allseq = random.sample(allseq, int(sys.argv[3]))
F = {}   # failure counters
def chk(name, ok):
    F[name] = F.get(name, 0) + (0 if ok else 1)
C = {'caseD': 0, 'caseA1': 0, 'caseA2': 0, 'orders': 0}

# ---- S0: facts that do not involve a reflection order ----
for u in perms:
    for i in range(n):
        for j in range(i + 1, n):
            x = mul_t(u, i, j)
            ew = tuple(1 if (u[i] > u[j] and i <= k < j) else 0 for k in range(n - 1))
            chk('S0a every edge of the tilted Bruhat graph has minimal weight', wt(u, x) == ew)
for a in allseq:
    f = T.flatten(a)
    for u in perms:
        for v in perms:
            if not lesssim(u, v, a): continue
            chk('S0b l(u,v) = l_a(v) - l_a(u)', dist(u, v) == ell_a(v, a) - ell_a(u, a))
            D = des(v, a)
            if not D and u != v:
                chk('S0c flatten(a) exists when Des_a(v) is empty and u != v', f is not None)
                if f is not None: chk('S0d u <~_flatten(a) v when Des_a(v) is empty', lesssim(u, v, f))
            for i1 in D:
                i = i1 - 1; r = a[i]
                us, vs = mul_t(u, i, i + 1), mul_t(v, i, i + 1)
                d = wt(u, v)
                br = lambda w: (1 if w[i] < r else 0) - (1 if w[i + 1] < r else 0)
                chk('S0e key identity <alpha_i, wt(u,v)> = br(v) - br(u)', pair(i, d) == br(v) - br(u))
                chk('S0f l_a(v s_i) = l_a(v) - 1', ell_a(vs, a) == ell_a(v, a) - 1)
                chk('S0g v s_i <~_a v with weight omega(v s_i)', lesssim(vs, v, a) and wt(vs, v) == omega(i, vs) and dist(vs, v) == 1)
                if i1 in des(u, a):
                    chk('S0h case D: us <~_a vs', lesssim(us, vs, a))
                    chk('S0i case D: s d = d + omega(us) - omega(vs) = wt(us,vs)', act_wt(i, d) == add(add(d, omega(i, us)), omega(i, vs), -1) == wt(us, vs))
                    chk('S0j case D: wt(us,v) = d + omega(us)', wt(us, v) == add(d, omega(i, us)))
                    chk('S0k case D: l(us,vs) = l(u,v)', dist(us, vs) == dist(u, v))
                else:
                    chk('S0l case A: u <~_a vs and us <~_a v', lesssim(u, vs, a) and lesssim(us, v, a))
                    chk('S0m case A: wt(u,vs) = d - omega(vs)', wt(u, vs) == add(d, omega(i, vs), -1))
                    chk('S0n case A: s d = d - omega(vs) - omega(u)', act_wt(i, d) == add(add(d, omega(i, vs), -1), omega(i, u), -1))
                    chk('S0o case A: l(u,vs) = l(u,v) - 1', dist(u, vs) == dist(u, v) - 1)
                    if lesssim(us, vs, a):
                        chk('S0p case A1: wt(us,vs) = s d and l(us,vs) = l(u,v) - 2', wt(us, vs) == act_wt(i, d) and dist(us, vs) == dist(u, v) - 2)

# ---- S1..S3: facts that involve a reflection order with alpha_i last and its conjugate ----
for i in range(n - 1):
    al = (i, i + 1)
    cand = [o for o in ORD if o[-1] == al]
    if len(cand) > maxo: cand = random.sample(cand, maxo)
    for o in cand:
        C['orders'] += 1
        o2 = (al,) + tuple(act_root(i, b) for b in o[:-1])          # the conjugate order, alpha_i first
        chk('S1 the conjugate order is a reflection order', is_reflection_order(o2))
        G = {x: series(x, o) for x in perms}                       # Gamma for o
        G2 = {x: series(x, o2) for x in perms}                     # Gamma for o2
        Fo = {x: series(x, o[:-1]) for x in perms}                 # alpha-free, o
        Fo2 = {x: series(x, o2[1:]) for x in perms}                # alpha-free, o2
        g = lambda S, x, y, lam: S[x].get((y, lam), ())
        s = lambda w: mul_t(w, i, i + 1)
        for x in perms:
            # (c): F'_{xs,ys}[s lam] = F_{x,y}[lam] for every endpoint and weight
            A = {(s(y), act_wt(i, lam)): p for (y, lam), p in Fo[x].items()}
            chk('S2c right multiplication by s matches the alpha-free paths of the two orders', A == Fo2[s(x)])
            for (y, lam), p in G[x].items():
                # (a): Gamma_{x,y}[lam] = F_{x,y}[lam] + z F_{x,ys}[lam - omega(ys)]
                chk('S2a split of the paths of the order with alpha last', p == psum(g(Fo, x, y, lam), zshift(g(Fo, x, s(y), add(lam, omega(i, s(y)), -1)))))
            for (y, lam), p in G2[x].items():
                # (b): Gamma'_{x,y}[lam] = F'_{x,y}[lam] + z F'_{xs,y}[lam - omega(x)]
                chk('S2b split of the paths of the order with alpha first', p == psum(g(Fo2, x, y, lam), zshift(g(Fo2, s(x), y, add(lam, omega(i, x), -1)))))
            for y in perms:
                chk('S2d minimal-weight part is the same for the two orders', g(G, x, y, wt(x, y)) == g(G2, x, y, wt(x, y)))
        P = lambda x, y: g(G, x, y, wt(x, y))
        for a in allseq:
            if a[i] != a[i + 1]: continue
            for u in perms:
                for v in perms:
                    if not lesssim(u, v, a) or (i + 1) not in des(v, a): continue
                    us, vs = s(u), s(v); d = wt(u, v)
                    if (i + 1) in des(u, a):
                        C['caseD'] += 1
                        chk('S3D1 F_{u,vs}[d - omega(vs)] = F_{us,v}[d + omega(us)]', g(Fo, u, vs, add(d, omega(i, vs), -1)) == g(Fo, us, v, add(d, omega(i, us))))
                        chk('S3D2 P_{u,v} = P_{us,vs}', P(u, v) == P(us, vs))
                    else:
                        chk('S3A0 P_{u,vs} = F_{u,vs}[d - omega(vs)]', P(u, vs) == g(Fo, u, vs, add(d, omega(i, vs), -1)))
                        if lesssim(us, vs, a):
                            C['caseA1'] += 1
                            chk('S3A1 P_{us,vs} = F_{u,v}[d] and no path through u', P(us, vs) == g(Fo, u, v, d) and g(Fo2, u, vs, add(act_wt(i, d), omega(i, us), -1)) == ())
                            chk('S3A1 P_{u,v} = P_{us,vs} + z P_{u,vs}', P(u, v) == psum(P(us, vs), zshift(P(u, vs))))
                        else:
                            C['caseA2'] += 1
                            chk('S3A2 F_{u,v}[d] = 0', g(Fo, u, v, d) == ())
                            chk('S3A2 P_{u,v} = z P_{u,vs}', P(u, v) == zshift(P(u, vs)))
        # ---- S4: minimal-weight increasing paths = increasing paths of the tilted Bruhat interval graph ----
        for u in perms:
            for v in perms:
                L = dist(u, v)
                inside = lambda w: dist(u, w) + dist(w, v) == L
                states = {u: {0: 1}}
                for (p_, q_) in o:
                    new = {}
                    for w, cnt in states.items():
                        y = mul_t(w, p_, q_)
                        if inside(y) and dist(u, w) + dist(w, y) + dist(y, v) == L:
                            tgt = new.setdefault(y, {})
                            for l_, c in cnt.items(): tgt[l_ + 1] = tgt.get(l_ + 1, 0) + c
                    for y, cnt in new.items():
                        tgt = states.setdefault(y, {})
                        for l_, c in cnt.items(): tgt[l_] = tgt.get(l_, 0) + c
                chk('S4 minimal-weight paths = paths of the tilted Bruhat interval graph', tuple(sorted(states.get(v, {}).items())) == P(u, v))
print('n=%d: sequences a: %d; orders with a simple root last that were tested: %d; instances: case D %d, case A1 %d, case A2 %d' % (n, len(allseq), C['orders'], C['caseD'], C['caseA1'], C['caseA2']))
for k in sorted(F): print('%8d failures  %s' % (F[k], k))
print('TOTAL FAILURES', sum(F.values()))
