# C6: planarity, treewidth 2 (series-parallel reduction), non-outerplanarity; plus an
# independent networkx cross-check of the C2 maximum ratio on small instances.
# Run: python3 c6_planar.py
import networkx as nx, sys
from collections import defaultdict

def v2(i):
    c = 0
    while i % 2 == 0:
        i //= 2; c += 1
    return c

def make(n, M):
    N = 2 ** M; rho = 3 * N // 2 + 2
    s = [M * rho ** g for g in range(n + 1)]
    atoms = []
    def build(g, off):
        if g == 0:
            atoms.append((off, off + s[0])); return off + s[0]
        pos = off + s[g - 1]
        for i in range(1, N + 1):
            pos = build(g - 1, pos)
            if i < N:
                pos += 2 ** v2(i) * s[g - 1] // M
        pos += s[g - 1]
        atoms.append((off, pos)); return pos
    S = build(n, 0)
    G = nx.MultiGraph()
    G.add_edges_from((x, x + 1) for x in range(S))
    for k, (a, b) in enumerate(atoms):
        prev = a
        for i in range(1, b - a):
            G.add_edge(prev, ('r', k, i)); prev = ('r', k, i)
        G.add_edge(prev, b)
    return G, S

def sp_reduce(G):
    """Treewidth <= 2 iff repeated removal of deg<=1 vertices, suppression of deg-2 vertices
    and merging of parallel edges empties the graph (simple-graph version)."""
    adj = defaultdict(set)
    for u, v in G.edges():
        if u != v:
            adj[u].add(v); adj[v].add(u)
    for u in list(G.nodes()):
        adj[u]
    stack = list(adj)
    alive = set(adj)
    while stack:
        u = stack.pop()
        if u not in alive: continue
        d = len(adj[u])
        if d <= 1:
            for w in adj[u]:
                adj[w].discard(u); stack.append(w)
            alive.discard(u); adj[u] = set()
        elif d == 2:
            a, b = adj[u]
            adj[a].discard(u); adj[b].discard(u)
            adj[a].add(b); adj[b].add(a)   # parallel edges merge automatically in sets
            alive.discard(u); adj[u] = set()
            stack += [a, b]
    return len(alive) == 0

for (n, M) in [(1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (4, 2), (1, 6), (2, 5)]:
    G, S = make(n, M)
    H = nx.Graph(G)
    assert H.number_of_edges() == G.number_of_edges(), "multi-edge present"
    planar, _ = nx.check_planarity(H)
    tw2 = sp_reduce(H)
    has_cycle = H.number_of_edges() >= H.number_of_nodes()
    tw_heur, _ = nx.algorithms.approximation.treewidth_min_degree(H)
    A = H.copy(); A.add_edges_from(('apex', v) for v in H.nodes())
    outer, _ = nx.check_planarity(A)
    line = f"(n,M)=({n},{M}) V={H.number_of_nodes()} E={H.number_of_edges()} planar={planar} SP-reducible(tw<=2)={tw2} has_cycle(tw>=2)={has_cycle} min_degree_heuristic_tw={tw_heur} outerplanar={outer}"
    ok = planar and tw2 and has_cycle and not outer
    if H.number_of_nodes() <= 3000:
        best = 0; arg = None
        for c in H.nodes():
            d = nx.single_source_shortest_path_length(H, c)
            cnt = defaultdict(int)
            for x in d.values(): cnt[x] += 1
            cum = 1
            for r in range(1, max(d.values()) + 1):
                cum += cnt[r]
                if cum / r > best: best = cum / r; arg = (c, r, cum)
        line += f" | nx max|B|/r={best:.4f} at {arg}"
    print(("PASS " if ok else "FAIL ") + line, flush=True)
