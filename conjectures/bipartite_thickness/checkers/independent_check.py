#!/usr/bin/env python3
"""Independent rebuild of the construction in ../PROOF.md, sections 1-6.

Written from the text of PROOF.md only (the author's programs were not read).
For an input (m, n) it builds k layers as explicit *descriptions* following
the drawing rule of Section 2 (hubs, intervals per hemisphere, consecutive
pairs) or Section 6 (a = 1), checks the shape of each description against the
text, derives the bare edge sets, and checks:
  (a) number of layers == ceil(mn / (2(m+n-2)));
  (b) after deleting added columns (labels >= n) and repeated edges, every edge
      of K_{m,n} lies in exactly one layer (and before deletion the only repeats
      are the s repeats of the last extra row);
  (c) every layer is planar: NetworkX check_planarity and the PyPI package
      `planarity` (C Boyer-Myrvold), on the layer before column deletion
      (a supergraph of the final layer) and, with --final, also on the final layer.

Usage:
  python3 independent_check.py pair M N
  python3 independent_check.py small MAX [--swap SWAPMAX]
  python3 independent_check.py boundary MAXM
  python3 independent_check.py exceptional MAXM [MINM]
  python3 independent_check.py below MAXM
  options: --procs P  --final  --nolib (skip library planarity)
"""
import sys
import time
from collections import defaultdict, Counter
from multiprocessing import Pool

import networkx as nx
import planarity


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def thickness_k(m, n):
    return -(-m * n // (2 * (m + n - 2)))


# ---------------------------------------------------------------- construction
def construct(m, n):
    """m <= n.  Returns (k, N, s, layers).  Each layer is a dict description."""
    k = thickness_k(m, n)
    if m <= 2 * k:
        layers = []
        for i in range(k):
            rows = [r for r in (2 * i, 2 * i + 1) if r < m]
            layers.append({'kind': 'small', 'rows': rows})
        return k, n, 0, layers, {}
    a = m - 2 * k
    d = 2 * k - 2
    need(1 <= a <= d, f"Section 1: a={a} not in [1,d={d}]")
    b = (2 * k * d) // a
    s = 2 * k * d - a * b
    N = 2 * k + b
    need(N >= n, f"Section 1: N={N} < n={n}")
    need(b >= 2 * k, "Section 1: b < 2k")
    if a == 1:
        return construct_a1(m, n, k, d, N)
    return construct_main(m, n, k, a, d, b, s, N)


def construct_a1(m, n, k, d, N):
    # Section 6.  Hubs P_i = 2i, Q_i = 2i+1, X = 2k.
    need(N == k * (2 * d + 2), "Section 6: N != k(2d+2)")
    G = 2 * d + 2
    X = 2 * k
    groups = []
    for i in range(k):
        base = i * G
        u, v = base, base + 1
        L = list(range(base + 2, base + 2 + d))
        R = list(range(base + 2 + d, base + 2 + 2 * d))
        groups.append((u, v, L, R))
    # pairs of L_i (for Q_i) and R_i (for P_i), one per other layer
    foreign = [dict() for _ in range(k)]  # layer j -> {hub: pair}
    for i in range(k):
        u, v, L, R = groups[i]
        others = [j for j in range(k) if j != i]
        Lp = [(L[2 * t], L[2 * t + 1]) for t in range(d // 2)]
        Rp = [(R[2 * t], R[2 * t + 1]) for t in range(d // 2)]
        need(len(Lp) == len(others) == k - 1, "Section 6: wrong number of pairs")
        for j, pl, pr in zip(others, Lp, Rp):
            foreign[j][2 * i + 1] = pl   # Q_i misses L_i
            foreign[j][2 * i] = pr       # P_i misses R_i
    layers = []
    for i in range(k):
        u, v, L, R = groups[i]
        layers.append({'kind': 'a1', 'P': 2 * i, 'Q': 2 * i + 1, 'X': X,
                       'u': u, 'v': v, 'L': L, 'R': R, 'foreign': foreign[i]})
    return k, N, 0, layers, {'a': 1, 'd': d, 'N': N}


def construct_main(m, n, k, a, d, b, s, N):
    total = 2 * k * d
    parts = [(x * b, (x + 1) * b if x < a - 1 else total) for x in range(a)]
    need(parts[-1][1] - parts[-1][0] == b + s, "part lengths")
    if b % 2 == 0:
        lay = [(0, k)] + [(i, i + k) for i in range(1, k)]
    else:
        lay = [(0, 2 * k - 1)] + [(i, i + k - 1) for i in range(1, k)]
    block_layer, block_hemi = {}, {}
    for L, (p, q) in enumerate(lay):
        block_layer[p], block_hemi[p] = L, 0
        block_layer[q], block_hemi[q] = L, 1
    need(sorted(block_layer) == list(range(2 * k)), "layer table is not a pairing")
    usual = list(range(N))
    changed = list(range(1, N - 1)) + [0, N - 1]
    orders = [changed if (b % 2 == 1 and L == 0) else usual for L in range(k)]

    hub = lambda j: j               # hub row of block j
    xrow = lambda x: 2 * k + x      # extra row X_x
    block_iv = defaultdict(list)    # block -> list of (kind, x, cols)
    row_pairs = {}                  # x -> list of pairs from the walk
    row_missed = {}
    for x in range(a):
        lo, hi = parts[x]
        c = 1 if (b % 2 == 1 and x % 2 == 0) else 0
        start_piece = end_piece = None
        whole = []
        touched = list(range(lo // d, (hi - 1) // d + 1))
        for j in touched:
            blo, bhi = j * d, (j + 1) * d
            h = min(hi, bhi) - max(lo, blo)
            need(h > 0, "empty intersection")
            need(not (lo > blo and hi < bhi), "part inside one block")
            if lo > blo:
                start_piece = (j, h)
            elif hi < bhi:
                end_piece = (j, h)
            else:
                whole.append((j, h))
        tl = [block_layer[j] for j in touched]
        need(len(set(tl)) == len(tl), f"Section 3: X_{x} touches two blocks of one layer")
        missed = [L for L in range(k) if L not in tl]
        row_missed[x] = missed
        whole.sort(key=lambda t: t[0], reverse=(x == a - 1))
        pos = c
        seq = []
        if start_piece:
            seq.append(('start',) + start_piece)
        for w in whole:
            seq.append(('whole',) + w)
        pairs = []
        for kind, j, h in seq:
            cols = [(pos + t) % N for t in range(h + 2)]
            block_iv[j].append((kind, x, cols))
            pos += h + 2
        for _ in missed:
            pairs.append(((pos) % N, (pos + 1) % N))
            pos += 2
        if end_piece:
            j, h = end_piece
            cols = [(pos + t) % N for t in range(h + 2)]
            block_iv[j].append(('end', x, cols))
            pos += h + 2
        need(x != a - 1 or end_piece is None, "last part has an ending piece")
        consumed = pos - c
        need(consumed == (N + s if x == a - 1 else N),
             f"Section 4: X_{x} consumed {consumed}, N={N}, s={s}")
        row_pairs[x] = pairs

    # hub pairs (Section 5)
    hub_pairs = {}   # j -> list of (pair, forced_layer or None)
    for j in range(2 * k):
        ivs = block_iv[j]
        need(1 <= len(ivs) <= 2, f"block {j} has {len(ivs)} intervals")
        need(sum(len(cv) - 2 for _, _, cv in ivs) == d, f"block {j} interiors != d")
        if len(ivs) == 2:
            # first interval = ending piece of X_{x-1}, second = starting piece of X_x
            e = [iv for iv in ivs if iv[0] == 'end']
            st = [iv for iv in ivs if iv[0] == 'start']
            need(len(e) == 1 and len(st) == 1, f"split block {j} kinds")
            first, second = e[0][2][1:-1], st[0][2][1:-1]
            interiors = [first, second]
        else:
            interiors = [ivs[0][2][1:-1]]
        plist = []
        if len(interiors) == 2 and len(interiors[0]) % 2 == 1:
            need(len(interiors[1]) % 2 == 1, f"block {j}: one odd one even piece")
            f, g = interiors
            plist.append(((f[-1], g[0]), 0))
            f, g = f[:-1], g[1:]
            interiors = [f, g]
        for it in interiors:
            need(len(it) % 2 == 0, f"block {j}: odd interior left")
            for t in range(0, len(it), 2):
                plist.append(((it[t], it[t + 1]), None))
        need(len(plist) == k - 1, f"hub {j}: {len(plist)} pairs, want k-1")
        hub_pairs[j] = plist

    def consecutive(order_pos, p):
        u, v = p
        return (order_pos[u] - order_pos[v]) % N in (1, N - 1)

    pos_changed = {c: i for i, c in enumerate(changed)}

    def assign(pairs_with_forced, layers_avail, who):
        """Return {layer: pair}."""
        res = {}
        free = []
        for p, f in pairs_with_forced:
            if f is not None:
                need(f in layers_avail and f not in res, f"{who}: forced layer unavailable")
                res[f] = p
            else:
                free.append(p)
        rest = [L for L in layers_avail if L not in res]
        if b % 2 == 1 and 0 in rest:
            ok = [p for p in free if consecutive(pos_changed, p)]
            need(ok, f"{who}: no pair consecutive in layer zero's order")
            res[0] = ok[0]
            free.remove(ok[0])
            rest.remove(0)
        need(len(free) == len(rest), f"{who}: pair count mismatch")
        for L, p in zip(rest, free):
            res[L] = p
        return res

    layer_pairs = [dict() for _ in range(k)]
    for j in range(2 * k):
        avail = [L for L in range(k) if L != block_layer[j]]
        for L, p in assign(hub_pairs[j], avail, f"hub {j}").items():
            layer_pairs[L][hub(j)] = p
    for x in range(a):
        for L, p in assign([(p, None) for p in row_pairs[x]], row_missed[x], f"X_{x}").items():
            layer_pairs[L][xrow(x)] = p

    layers = []
    for L, (p, q) in enumerate(lay):
        hemis = []
        for j in (p, q):
            hemis.append((hub(j), [(xrow(x), cols) for _, x, cols in block_iv[j]]))
        layers.append({'kind': 'main', 'order': orders[L], 'hemis': hemis,
                       'pairs': layer_pairs[L]})
    return k, N, s, layers, {'a': a, 'b': b, 'd': d, 's': s, 'N': N}


# ---------------------------------------------------------------- shape checks
def check_shape(m, N, k, layer, L, info):
    kind = layer['kind']
    if kind == 'small':
        need(len(layer['rows']) <= 2, "small: >2 rows")
        return
    if kind == 'a1':
        G = set([layer['u'], layer['v']] + layer['L'] + layer['R'])
        need(len(G) == 2 * info['d'] + 2, "a1: group size")
        used = set()
        for h, pr in layer['foreign'].items():
            need(h not in (layer['P'], layer['Q'], layer['X']), "a1: foreign hub is local")
            need(pr[0] != pr[1] and not (set(pr) & G), "a1: foreign pair inside group")
            need(not (set(pr) & used), "a1: foreign pairs overlap")
            used |= set(pr)
        need(len(layer['foreign']) == 2 * k - 2, "a1: foreign hub count")
        return
    order = layer['order']
    need(sorted(order) == list(range(N)), "order is not a permutation")
    pos = {c: i for i, c in enumerate(order)}

    def fwd_consecutive(cols):
        return all((pos[cols[t + 1]] - pos[cols[t]]) % N == 1 for t in range(len(cols) - 1))

    seen_rows = []
    for hubrow, ivs in layer['hemis']:
        seen_rows.append(hubrow)
        need(1 <= len(ivs) <= 2, f"layer {L}: {len(ivs)} intervals in a hemisphere")
        union = set()
        for row, cols in ivs:
            seen_rows.append(row)
            need(len(set(cols)) == len(cols), f"layer {L}: interval repeats a column")
            need(3 <= len(cols) < N, f"layer {L}: interval length {len(cols)}")
            need(fwd_consecutive(cols) or fwd_consecutive(cols[::-1]),
                 f"layer {L}: interval of row {row} not consecutive in this layer's order")
            union |= set(cols)
        if len(ivs) == 2:
            A, B = ivs[0][1], ivs[1][1]
            inter = set(A) & set(B)
            need(len(inter) <= 1, f"layer {L}: intervals overlap in {len(inter)} columns")
            if inter:
                (c,) = inter
                need(c in (A[0], A[-1]) and c in (B[0], B[-1]),
                     f"layer {L}: shared column {c} is not an endpoint of both")
        need(N - len(union) >= 2, f"layer {L}: fewer than two columns left to the hub")
    pr_rows = set(layer['pairs'])
    for r, p in layer['pairs'].items():
        need(p[0] != p[1] and (pos[p[0]] - pos[p[1]]) % N in (1, N - 1),
             f"layer {L}: pair {p} of row {r} not consecutive in this layer's order")
    need(len(seen_rows) == len(set(seen_rows)), f"layer {L}: a row used twice")
    need(not (pr_rows & set(seen_rows)), f"layer {L}: a drawn row also has a pair")
    need(set(seen_rows) | pr_rows == set(range(m)), f"layer {L}: rows missing")


def edges_of(layer, N):
    kind = layer['kind']
    E = []
    if kind == 'small':
        for r in layer['rows']:
            E += [(r, c) for c in range(N)]
    elif kind == 'a1':
        G = [layer['u'], layer['v']] + layer['L'] + layer['R']
        E += [(layer['X'], c) for c in G]
        Rs, Ls = set(layer['R']), set(layer['L'])
        E += [(layer['P'], c) for c in range(N) if c not in Rs]
        E += [(layer['Q'], c) for c in range(N) if c not in Ls]
        for h, (u, v) in layer['foreign'].items():
            E += [(h, u), (h, v)]
    else:
        for hubrow, ivs in layer['hemis']:
            interior = set()
            for row, cols in ivs:
                interior |= set(cols[1:-1])
                E += [(row, c) for c in cols]
            E += [(hubrow, c) for c in range(N) if c not in interior]
        for r, (u, v) in layer['pairs'].items():
            E += [(r, u), (r, v)]
    need(len(E) == len(set(E)), "a layer contains a repeated edge")
    return E


def planar_both(E, m, uselib=True):
    """E: list of (row, col).  Vertex ids: row r -> r, col c -> m + c."""
    el = [(r, m + c) for r, c in E]
    if not el:
        return True, True
    G = nx.Graph()
    G.add_edges_from(el)
    p1, _ = nx.check_planarity(G)
    p2 = planarity.is_planar(el) if uselib else None
    return p1, p2


# ---------------------------------------------------------------- full check
def check_pair(args):
    m_in, n_in, final, uselib = args
    swapped = m_in > n_in
    m, n = (n_in, m_in) if swapped else (m_in, n_in)
    t0 = time.time()
    try:
        k_want = thickness_k(m, n)
        k, N, s, layers, info = construct(m, n)
        need(len(layers) == k_want, f"(a) {len(layers)} layers, want {k_want}")
        cnt = Counter()
        nedges_final = 0
        seen = set()
        for L, lay in enumerate(layers):
            check_shape(m, N, k, lay, L, info)
            E = edges_of(lay, N)
            need(len(E) <= 2 * (m + N - 2) or lay['kind'] == 'small',
                 f"layer {L}: {len(E)} edges exceeds Euler bound")
            cnt.update(E)
            p1, p2 = planar_both(E, m, uselib)
            need(p1, f"layer {L}: NetworkX says NOT planar (before deletion)")
            need(p2 in (True, None), f"layer {L}: planarity lib says NOT planar (before deletion)")
            Ef = [e for e in E if e[1] < n and e not in seen]
            seen |= set(Ef)
            nedges_final += len(Ef)
            if final:
                p1, p2 = planar_both(Ef, m, uselib)
                need(p1 and p2 in (True, None), f"layer {L}: final layer NOT planar")
        # (b) coverage before deletion: every (r,c), c<N, at least once; repeats only on last row, s of them
        need(len(cnt) == m * N, f"(b) {m*N - len(cnt)} edges of K_(m,N) uncovered")
        reps = [(e, c) for e, c in cnt.items() if c > 1]
        need(sum(c - 1 for _, c in reps) == s, f"(b) {sum(c-1 for _, c in reps)} repeats, s={s}")
        need(all(e[0] == m - 1 for e, _ in reps), "(b) repeat not on the last extra row")
        # after deletion: exact partition of K_{m,n}
        need(nedges_final == m * n and len(seen) == m * n
             and all(0 <= r < m and 0 <= c < n for r, c in seen), "(b) final partition wrong")
        return (m_in, n_in, True, k, nedges_final, '', time.time() - t0)
    except Fail as ex:
        return (m_in, n_in, False, None, 0, str(ex), time.time() - t0)


def boundary_pairs(maxm, parity=None):
    out = []
    for m in range(1, maxm + 1):
        for k in range(1, m):
            if not 2 * k < m:
                break
            n = (2 * k * (m - 2)) // (m - 2 * k)
            if n >= m and m + n >= 3:
                if parity == 'odd' and not (m % 2 == 1 and n % 2 == 1):
                    continue
                out.append((m, n))
    return out


def main():
    argv = sys.argv[1:]
    procs = 4
    final = '--final' in argv
    uselib = '--nolib' not in argv
    if '--procs' in argv:
        procs = int(argv[argv.index('--procs') + 1])
    mode = argv[0]
    tasks = []
    if mode == 'pair':
        tasks = [(int(argv[1]), int(argv[2]))]
    elif mode == 'small':
        mx = int(argv[1])
        tasks = [(m, n) for m in range(1, mx + 1) for n in range(m, mx + 1) if m + n >= 3]
        if '--swap' in argv:
            sw = int(argv[argv.index('--swap') + 1])
            tasks += [(n, m) for m in range(1, sw + 1) for n in range(m + 1, sw + 1) if m + n >= 3]
    elif mode == 'boundary':
        tasks = boundary_pairs(int(argv[1]))
    elif mode == 'exceptional':
        lo = int(argv[2]) if len(argv) > 2 and argv[2].isdigit() else 1
        tasks = [p for p in boundary_pairs(int(argv[1]), 'odd') if p[0] >= lo]
    elif mode == 'below':
        st = set()
        for m, n in boundary_pairs(int(argv[1])):
            k = thickness_k(m, n)
            cand = {n - 1, n - 2}
            if m > 2 * k:
                a, d = m - 2 * k, 2 * k - 2
                N = 2 * k + (2 * k * d) // a
                cand |= {N - 1, N - 2}
            for n2 in cand:
                if n2 >= m and m + n2 >= 3:
                    st.add((m, n2))
        tasks = sorted(st)
    tasks.sort(key=lambda t: -(t[0] * t[1]))   # big first for load balance
    t0 = time.time()
    tot_pairs = tot_layers = tot_edges = 0
    fails = []
    print(f"mode={mode} args={argv} tasks={len(tasks)} final={final} lib={uselib} "
          f"networkx={nx.__version__} planarity={planarity.__version__}", flush=True)
    with Pool(procs) as pool:
        for i, (m, n, ok, k, ne, msg, dt) in enumerate(
                pool.imap_unordered(check_pair, [(m, n, final, uselib) for m, n in tasks])):
            tot_pairs += 1
            if ok:
                tot_layers += k
                tot_edges += ne
            else:
                fails.append((m, n, msg))
                print(f"FAIL m={m} n={n}: {msg}", flush=True)
            if dt > 20 or i % 200 == 0:
                print(f"  [{i+1}/{len(tasks)}] m={m} n={n} ok={ok} {dt:.1f}s elapsed={time.time()-t0:.0f}s",
                      flush=True)
    print(f"TOTAL mode={mode}: pairs={tot_pairs} layers={tot_layers} edges={tot_edges} "
          f"failures={len(fails)} time={time.time()-t0:.1f}s", flush=True)
    for f in fails:
        print("FAILURE", f)


if __name__ == '__main__':
    main()
