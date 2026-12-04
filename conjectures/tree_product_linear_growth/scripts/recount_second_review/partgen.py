#!/usr/bin/env python3
"""Part D generator: tree-partitions of G_{n,M} of several kinds, written from scratch.

Vertex numbering is the same as gnm.h: base vertices 0..S, then for each atom in preorder
(atom pushed before its sub-atoms) its |A|-1 internal rung vertices in order from a to b.

Output file format (one partition per file):
  line 1: n M kind-description
  line 2: number of tree nodes
  line 3: number of tree edges, then pairs
  line 4: phi[v] for v = 0..V-1
Every partition is re-validated here (and again by tptest.cpp).
Usage: partgen.py n M count seed outdir
"""
import sys, random, collections

def build(n, M):
    N = 2 ** M; rho = 3 * N // 2 + 2
    s = [M * rho ** g for g in range(n + 1)]
    atoms = []  # (a, b, gen, subs)
    def rec(gen, o):
        idx = len(atoms); atoms.append([o, o + s[gen], gen, []])
        if gen == 0: return idx
        sg = s[gen - 1]; x = o + sg; subs = []
        for i in range(1, N + 1):
            subs.append(rec(gen - 1, x)); x += sg
            if i < N:
                v = (i & -i).bit_length() - 1
                x += (2 ** v) * sg // M
        x += sg
        assert x == o + s[gen]
        atoms[idx][3] = subs
        return idx
    rec(n, 0)
    S = s[n]
    V = S + 1; rstart = []
    for A in atoms: rstart.append(V); V += A[1] - A[0] - 1
    edges = [(x, x + 1) for x in range(S)]
    for ai, A in enumerate(atoms):
        a, b = A[0], A[1]; prev = a
        for i in range(1, b - a):
            w = rstart[ai] + i - 1; edges.append((prev, w)); prev = w
        edges.append((prev, b))
    return dict(n=n, M=M, N=N, s=s, atoms=atoms, S=S, V=V, rstart=rstart, edges=edges)

class Tree:
    def __init__(self):
        self.adj = [[]]; self.parent = [-1]; self.depth = [0]
    def new_child(self, t):
        u = len(self.adj); self.adj.append([]); self.adj[t].append(u); self.adj[u].append(t)
        self.parent.append(t); self.depth.append(self.depth[t] + 1); return u
    def nnodes(self): return len(self.adj)
    def path(self, x, y):
        # general tree path by BFS (parent pointers may be stale after edits)
        prev = {x: None}; dq = collections.deque([x])
        while dq:
            t = dq.popleft()
            if t == y: break
            for w in self.adj[t]:
                if w not in prev: prev[w] = t; dq.append(w)
        out = [y]
        while out[-1] != x: out.append(prev[out[-1]])
        return out[::-1]

def own_steps(G, A):
    """Sequence describing atom A=[a,b]: list of ('step', x->x+1) and ('sub', atom index)."""
    a, b, gen, subs = G['atoms'][A]
    seq = []; x = a
    for B in subs:
        while x < G['atoms'][B][0]: seq.append(('step', x)); x += 1
        seq.append(('sub', B)); x = G['atoms'][B][1]
    while x < b: seq.append(('step', x)); x += 1
    return seq

def embed_base(G, T, rng, modefun):
    """Lazy walk of the base path on a growing tree; modefun(atom) -> mode."""
    phi = [None] * (G['S'] + 1)
    phi[0] = 0
    def emb(A, r):
        a, b, gen, subs = G['atoms'][A]
        mode = modefun(A)
        seq = own_steps(G, A)
        nown = sum(1 for e in seq if e[0] == 'step')
        q = rng.randint(1, max(1, nown // 3))  # depth target for 'partial'
        cur = r; done = 0
        for e in seq:
            if e[0] == 'sub':
                cur = emb(e[1], cur); continue
            x = e[1]; rem = nown - done; done += 1
            dep = T.depth[cur] - T.depth[r]
            if gen == 0:
                m = mode if mode in ('fold', 'lazy', 'stay') else ('pinch0' if mode in ('pinch', 'partial') else 'random')
            else: m = mode
            if m == 'fold': nxt = T.new_child(cur)
            elif m == 'stay': nxt = cur
            elif m == 'lazy': nxt = cur if rng.random() < 0.4 else T.new_child(cur)
            elif m in ('pinch', 'pinch0'):
                if rem <= dep: nxt = T.parent[cur]
                elif done <= nown // 2: nxt = T.new_child(cur)
                else: nxt = T.parent[cur] if dep > 0 else cur
            elif m == 'partial':
                if done <= (nown + q) // 2: nxt = T.new_child(cur)
                else: nxt = T.parent[cur] if dep > q else cur
            elif m == 'random':
                u = rng.random()
                if u < 0.5: nxt = T.new_child(cur)
                elif u < 0.8 and dep > 0: nxt = T.parent[cur]
                else: nxt = cur
            else: raise ValueError(m)
            phi[x + 1] = nxt; cur = nxt
        assert phi[b] == cur
        return cur
    emb(0, 0)
    return phi

def complete_rungs(G, T, phi_base, rng, rmode):
    phi = phi_base + [None] * (G['V'] - G['S'] - 1)
    for ai, A in enumerate(G['atoms']):
        a, b = A[0], A[1]; L = b - a
        P = T.path(phi[a], phi[b]); d = len(P) - 1
        assert d <= L
        extra = L - d
        mode = rmode if rmode != 'mixed' else rng.choice(['stay', 'pendant', 'wander'])
        W = list(P)
        if mode == 'stay' or extra < 2:
            for _ in range(extra):
                j = rng.randrange(len(W)); W.insert(j, W[j])
        elif mode == 'pendant':
            j = rng.randrange(len(W)); e = extra // 2; t = W[j]; chain = []
            for _ in range(e): t = T.new_child(t); chain.append(t)
            W = W[:j + 1] + chain + chain[::-1][1:] + [W[j]] + W[j + 1:]
            if extra % 2: W.insert(0, W[0])
        elif mode == 'wander':
            j = rng.randrange(len(W)); e = extra // 2; t = W[j]; chain = []
            for _ in range(e):
                t = rng.choice(T.adj[t]) if T.adj[t] else t; chain.append(t)
            W = W[:j + 1] + chain + chain[::-1][1:] + [W[j]] + W[j + 1:]
            if extra % 2: W.insert(0, W[0])
        assert len(W) == L + 1 and W[0] == phi[a] and W[-1] == phi[b], (len(W), L)
        for i in range(1, L): phi[G['rstart'][ai] + i - 1] = W[i]
    return phi

def tree_from_partition(G, cl):
    """cl: cluster id per vertex. Repair cycles of the quotient by merging; return (T adj, phi)."""
    V = G['V']; adjG = [[] for _ in range(V)]
    for u, v in G['edges']: adjG[u].append(v); adjG[v].append(u)
    par = list(range(max(cl) + 1))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    while True:
        Q = collections.defaultdict(set)
        for u, v in G['edges']:
            cu, cv = f(cl[u]), f(cl[v])
            if cu != cv: Q[cu].add(cv); Q[cv].add(cu)
        nodes = set(f(cl[v]) for v in range(V))
        # BFS spanning tree, find non-tree edge
        start = next(iter(nodes)); prev = {start: None}; dep = {start: 0}; dq = collections.deque([start]); bad = None
        while dq and bad is None:
            t = dq.popleft()
            for w in Q[t]:
                if w not in prev: prev[w] = t; dep[w] = dep[t] + 1; dq.append(w)
                elif prev[t] != w and w != t: bad = (t, w); break
        if bad is None: break
        x, y = bad; px, py = [x], [y]
        while px[-1] != py[-1]:
            if dep[px[-1]] >= dep[py[-1]]: px.append(prev[px[-1]])
            else: py.append(prev[py[-1]])
        for c in px + py: par[f(c)] = f(x)
    ids = {}; phi = []
    for v in range(V):
        c = f(cl[v])
        if c not in ids: ids[c] = len(ids)
        phi.append(ids[c])
    E = set()
    for u, v in G['edges']:
        if phi[u] != phi[v]: E.add((min(phi[u], phi[v]), max(phi[u], phi[v])))
    T = Tree(); T.adj = [[] for _ in range(len(ids))]
    for x, y in E: T.adj[x].append(y); T.adj[y].append(x)
    return T, phi

def bfs_layer_partition(G, rng):
    V = G['V']; adjG = [[] for _ in range(V)]
    for u, v in G['edges']: adjG[u].append(v); adjG[v].append(u)
    root = rng.randrange(V); dist = [-1] * V; dist[root] = 0; dq = collections.deque([root])
    while dq:
        x = dq.popleft()
        for y in adjG[x]:
            if dist[y] < 0: dist[y] = dist[x] + 1; dq.append(y)
    par = list(range(V))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    layers = collections.defaultdict(list)
    for v in range(V): layers[dist[v]].append(v)
    cl = [0] * V
    for i in sorted(layers, reverse=True):
        for v in layers[i]:
            for w in adjG[v]:
                if dist[w] >= i: par[f(v)] = f(w)
        for v in layers[i]: cl[v] = f(v) * 1 + 0
        # make cluster ids unique per layer: (layer, root)
        for v in layers[i]: cl[v] = (i, f(v))
    ids = {}; cl2 = []
    for v in range(V):
        if cl[v] not in ids: ids[cl[v]] = len(ids)
        cl2.append(ids[cl[v]])
    return tree_from_partition(G, cl2)

def random_clusters(G, rng, k):
    V = G['V']; adjG = [[] for _ in range(V)]
    for u, v in G['edges']: adjG[u].append(v); adjG[v].append(u)
    cl = [-1] * V; seeds = rng.sample(range(V), k); fr = []
    for i, sd in enumerate(seeds): cl[sd] = i; fr.append(sd)
    while fr:
        j = rng.randrange(len(fr)); x = fr[j]
        nb = [y for y in adjG[x] if cl[y] < 0]
        if not nb: fr[j] = fr[-1]; fr.pop(); continue
        y = rng.choice(nb); cl[y] = cl[x]; fr.append(y)
    return tree_from_partition(G, cl)

def derive(G, T, phi, rng):
    """(e): merge adjacent tree nodes, subdivide tree edges with empty nodes, add empty pendants, split bags."""
    adj = [list(x) for x in T.adj]; phi = list(phi)
    ops = []
    for _ in range(rng.randint(1, 6)):
        op = rng.choice(['merge', 'subdivide', 'pendant', 'split'])
        nn = len(adj)
        if op == 'merge':
            t = rng.randrange(nn)
            if not adj[t]: continue
            u = rng.choice(adj[t])  # merge u into t
            for w in adj[u]:
                adj[w].remove(u)
                if w != t and w not in adj[t]: adj[t].append(w); adj[w].append(t)
            adj[u] = []
            phi = [t if x == u else x for x in phi]
            # renumber to drop u
            m = {x: (x if x < u else x - 1) for x in range(nn) if x != u}
            adj = [[m[w] for w in adj[x]] for x in range(nn) if x != u]
            phi = [m[x] for x in phi]
        elif op == 'subdivide':
            t = rng.randrange(nn)
            if not adj[t]: continue
            u = rng.choice(adj[t]); z = nn; adj.append([t, u])
            adj[t][adj[t].index(u)] = z; adj[u][adj[u].index(t)] = z
            # an empty node between t,u breaks validity of edges between bags t,u unless we move
            # one side: move the whole bag of u into z (z adjacent to t, and u's other neighbours?)
            # -> instead: only allowed if no G-edge joins bags t and u
            ok = True
            bt = set(v for v in range(len(phi)) if phi[v] == t)
            for a_, b_ in G['edges']:
                if (phi[a_] == t and phi[b_] == u) or (phi[a_] == u and phi[b_] == t): ok = False; break
            if not ok:
                # undo
                adj[t][adj[t].index(z)] = u; adj[u][adj[u].index(z)] = t; adj.pop(); continue
        elif op == 'pendant':
            t = rng.randrange(nn); z = nn; adj.append([t]); adj[t].append(z)
            for _ in range(rng.randint(0, 3)):
                z2 = len(adj); adj.append([z]); adj[z].append(z2); z = z2
        elif op == 'split':
            t = rng.randrange(nn)
            bag = [v for v in range(len(phi)) if phi[v] == t]
            if len(bag) < 2: continue
            nbr = collections.defaultdict(list)
            for a_, b_ in G['edges']: nbr[a_].append(b_); nbr[b_].append(a_)
            z = nn; adj.append([t]); adj[t].append(z)
            moved = set()
            cand = [v for v in bag if all(phi[w] == t for w in nbr[v])]
            if not cand: adj.pop(); adj[t].pop(); continue
            v0 = rng.choice(cand); moved.add(v0); phi[v0] = z
            for _ in range(rng.randint(0, len(bag))):
                c2 = [v for v in bag if v not in moved and all(phi[w] in (t, z) for w in nbr[v])]
                if not c2: break
                v = rng.choice(c2); moved.add(v); phi[v] = z
            # moved vertices may only have neighbours in t or z: re-verify
            for v in moved:
                assert all(phi[w] in (t, z) for w in nbr[v])
        ops.append(op)
    T2 = Tree(); T2.adj = adj
    return T2, phi, ops

def validate(G, T, phi):
    nn = len(T.adj)
    E = set()
    for x in range(nn):
        for y in T.adj[x]:
            if x == y: return "loop"
            E.add((min(x, y), max(x, y)))
    if len(E) != nn - 1: return f"tree edges {len(E)} vs nodes {nn}"
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in T.adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    if len(seen) != nn: return "tree disconnected"
    if len(phi) != G['V'] or any(p is None or not (0 <= p < nn) for p in phi): return "phi undefined"
    for u, v in G['edges']:
        if phi[u] != phi[v] and (min(phi[u], phi[v]), max(phi[u], phi[v])) not in E: return f"edge {u}-{v} not respected"
    return None

def write(fn, G, T, phi, kind):
    E = set()
    for x in range(len(T.adj)):
        for y in T.adj[x]: E.add((min(x, y), max(x, y)))
    with open(fn, 'w') as f:
        f.write(f"{G['n']} {G['M']} {kind}\n{len(T.adj)}\n{len(E)} " + " ".join(f"{x} {y}" for x, y in sorted(E)) + "\n")
        f.write(" ".join(map(str, phi)) + "\n")

def main():
    n, M, count, seed, outdir = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    rng = random.Random(seed)
    G = build(n, M)
    made = 0; kinds = collections.Counter(); produced = []; seen_keys = set(); dups = 0
    plan = []
    for i in range(count):
        plan.append(['fold', 'fold-lazy', 'pinch', 'mixed', 'mixed', 'mixed', 'bfs', 'clusters', 'derived', 'derived'][i % 10])
    for i, kind in enumerate(plan):
        rmode = rng.choice(['stay', 'pendant', 'wander', 'mixed'])
        if kind in ('fold', 'fold-lazy', 'pinch', 'mixed') or (kind == 'derived' and not produced):
            T = Tree()
            if kind == 'fold': mf = lambda A: 'fold'; rmode = rng.choice(['stay', 'stay', 'pendant'])
            elif kind == 'fold-lazy': mf = lambda A: 'lazy'
            elif kind == 'pinch': mf = lambda A: 'pinch'
            else:
                ch = {}
                weights = [rng.random() for _ in range(5)]
                def mf(A, ch=ch, weights=weights):
                    if A not in ch: ch[A] = rng.choices(['fold', 'pinch', 'partial', 'random', 'lazy'], weights)[0]
                    return ch[A]
            pb = embed_base(G, T, rng, mf)
            phi = complete_rungs(G, T, pb, rng, rmode)
            desc = f"{kind}/rungs={rmode}"
        elif kind == 'bfs':
            T, phi = bfs_layer_partition(G, rng); desc = "bfs-layering"
        elif kind == 'clusters':
            k = rng.randint(2, max(3, G['V'] // rng.choice([3, 5, 10, 30])))
            T, phi = random_clusters(G, rng, k); desc = f"random-clusters k={k}"
        else:
            src = rng.choice(produced)
            T, phi, ops = derive(G, src[0], src[1], rng); desc = f"derived-from[{src[2]}] ops={'+'.join(ops)}"
        err = validate(G, T, phi)
        if err: print("INVALID", desc, err); continue
        key = hash((tuple(phi), tuple(sorted((min(x, y), max(x, y)) for x in range(len(T.adj)) for y in T.adj[x]))))
        if key in seen_keys: dups += 1; continue
        seen_keys.add(key)
        fn = f"{outdir}/p_{n}_{M}_{i:04d}.txt"; write(fn, G, T, phi, desc)
        produced.append((T, phi, desc)); kinds[kind] += 1; made += 1
    print(f"n={n} M={M}: wrote {made} valid, pairwise distinct partitions: {dict(kinds)}; {dups} duplicates dropped")

if __name__ == "__main__":
    main()
