"""Families of triangulations (function fam) for the other programs here. Run by itself, it draws them by the
round-by-round weights of an earlier attempt, and prints how small the smallest face gets: usage: families.py family sizes...
The rounds contract independent sets of low-degree corners, as in I. Pak, hexagon:2612.05654, Lemma 2.1."""
import sys, random, math
from mpmath import mp, mpf
mp.prec = 1200

def tri_from_faces(F):
    adj = {}
    for a, b, c in F:
        for x, y in ((a, b), (b, c), (c, a)):
            adj.setdefault(x, {})[y] = 1; adj.setdefault(y, {})[x] = 1
    return adj

def fam(name, n, seed=0):
    rnd = random.Random(seed)
    if name == 'fan':                       # always insert next to the same outer edge
        F = [(0, 1, 2)]; v = 3
        while v < n:
            a, b, c = F.pop(0) if False else F[-1]; F.pop()
            F += [(b, c, v), (c, a, v), (a, b, v)]; v += 1
        return F
    if name in ('stack', 'spiral'):         # random stacked / always the newest face, rotating
        F = [(0, 1, 2)]; v = 3
        while v < n:
            i = rnd.randrange(len(F)) if name == 'stack' else len(F) - 1
            a, b, c = F.pop(i); F += [(a, b, v), (c, a, v), (b, c, v)] ; v += 1
        return F
    if name == 'nested':                    # nested triangles joined as octahedra, corner in the last
        k = (n - 4) // 3; F = []; o = (0, 1, 2); v = 3
        for _ in range(k):
            p = (v, v + 1, v + 2); v += 3
            for i in range(3):
                j = (i + 1) % 3
                F += [(o[i], o[j], p[i]), (o[j], p[j], p[i])]
            o = p
        F += [(o[0], o[1], v), (o[1], o[2], v), (o[2], o[0], v)]
        return F
    if name == 'flip':                      # random triangulation by flips from a stacked one
        F = set(tuple(f) for f in fam('stack', n, seed))
        def key(a, b): return (a, b)
        E = {}
        for f in F:
            for i in range(3): E[(f[i], f[(i + 1) % 3])] = f[(i + 2) % 3]
        for _ in range(30 * n):
            a, b = rnd.choice(sorted(E)) if n < 60 else rnd.choice(list(E))
            if (b, a) not in E: continue
            c, d = E[(a, b)], E[(b, a)]
            if (c, d) in E or (d, c) in E or c == d: continue
            for e in ((a, b), (b, a)): del E[e]
            # faces a b c and b a d become  d b c?  -> (a,d,c),(d,b,c)
            E[(a, d)] = c; E[(d, c)] = a; E[(c, a)] = d
            E[(d, b)] = c; E[(b, c)] = d; E[(c, d)] = b
        seen = set(); G = []
        for (a, b), c in E.items():
            k = min((a, b, c), (b, c, a), (c, a, b))
            if k not in seen: seen.add(k); G.append(k)
        return G

def hierarchy(adj, maxdeg=11):
    """returns contraction edges, by round, as edges of the ORIGINAL graph; big-degree corners are left for later rounds"""
    A = {v: {w: (v, w) for w in N} for v, N in adj.items()}; rounds = []     # value: an original edge that maps here
    while len(A) > 4:
        inner = sorted((v for v in A if v > 2), key=lambda v: len(A[v])); bad = set(); used = []
        for u in inner:
            if len(A[u]) > maxdeg and used: break
            if u in bad or len(A) <= 4: continue
            for v in sorted(A[u], key=lambda v: len(A[v])):
                if len(A[u].keys() & A[v].keys()) == 2 and v not in used:
                    break
            else: continue
            used.append(u); orig = A[u][v]; rounds_edge = orig
            bad |= set(A[u]) | {u}
            for w, e in A[u].items():
                del A[w][u]
                if w != v and w not in A[v]: A[v][w] = (e[1], e[0]) if False else e; A[w][v] = (e[1], e[0])
            del A[u]
            rounds.append((len(A), rounds_edge)) if False else None
            yieldr.append((rnd_no[0], rounds_edge))
        rnd_no[0] += 1
    u = max(A); v = min(A[u], key=lambda x: x); yieldr.append((rnd_no[0], A[u][v]))
    return

yieldr = []; rnd_no = [0]

def drawing(adj, c):
    """star-mesh elimination of inner corners, then back substitution. Everything stays positive."""
    W = {v: {w: mpf(c.get(frozenset((v, w)), 1)) for w in N} for v, N in adj.items()}; order = []
    todo = {v for v in W if v > 2}
    while todo:
        u = min(todo, key=lambda v: len(W[v])); todo.discard(u); N = W.pop(u); s = sum(N.values()); order.append((u, N, s))
        L = list(N)
        for x in L: del W[x][u]
        for i, x in enumerate(L):
            for y in L[i + 1:]:
                t = N[x] * N[y] / s; W[x][y] = W[x].get(y, 0) + t; W[y][x] = W[x][y]
    P = {0: (mpf(0), mpf(0)), 1: (mpf(1), mpf(0)), 2: (mpf(0), mpf(1))}
    for u, N, s in reversed(order):
        P[u] = (sum(w * P[x][0] for x, w in N.items()) / s, sum(w * P[x][1] for x, w in N.items()) / s)
    return P

def minarea(F, P):
    m = None
    for a, b, c in F:
        if {a, b, c} == {0, 1, 2}: continue
        d = abs((P[b][0] - P[a][0]) * (P[c][1] - P[a][1]) - (P[b][1] - P[a][1]) * (P[c][0] - P[a][0]))
        m = d if m is None else min(m, d)
    return m

if __name__ == '__main__':
    name = sys.argv[1]
    print('family %s: entries are  -log(smallest doubled face area)/log(n)  (a power law keeps this bounded)' % name)
    print('fixed: every contraction edge has weight H, other edges 1.  first/last: weight H^(rounds-r) or H^r for an edge')
    print('contracted in round r (still at most a power of n, since there are O(log n) rounds)')
    heads = ['H=1', 'H=4', 'H=64', '16n^2', 'first 2', 'first 4', 'first 8', 'last 2', 'last 4', 'last 8']
    print('%6s %6s | ' % ('n', 'rounds') + ' '.join('%8s' % h for h in heads))
    for n in map(int, sys.argv[2:]):
        F = fam(name, n); adj = tri_from_faces(F); N = len(adj)
        assert sum(len(x) for x in adj.values()) // 2 == 3 * N - 6
        yieldr.clear(); rnd_no[0] = 0; hierarchy(adj); R = rnd_no[0]; out = []
        W = [lambda r, H=H: H for H in (1, 4, 64, 16 * N * N)] + [lambda r, H=H: H ** (R - r) for H in (2, 4, 8)] + [lambda r, H=H: H ** (r + 1) for H in (2, 4, 8)]
        for w in W:
            c = {frozenset(e): w(r) for r, e in yieldr}
            out.append(float(-mp.log(minarea(F, drawing(adj, c))) / mp.log(N)))
        print('%6d %6d | ' % (N, R) + ' '.join('%8.2f' % x for x in out), flush=True)
