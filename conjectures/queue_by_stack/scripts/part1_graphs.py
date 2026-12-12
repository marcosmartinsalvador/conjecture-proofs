#!/usr/bin/env python3
"""Part I (Sections 1 to 3) on small cases: the tree of copies, its three-stack layout,
and what a queue layout forces.  Part I is checked in Lean; this program tests the same
statements independently on small instances, following the formulas of the text.

Tests (numbering of PROOF.md).
  Lemma 2.1   pre_h: prefix criterion (a), child formula (b), injectivity (c), for all
              nodes of the trees of height h <= 7.
  Lemma 2.2   for all pairs of non-root nodes nu x, mu y of equal colour kappa, h <= 5.
  Lemma 2.4   beta_m is injective with values below 3*2^m, m = 1..10.
  Lemma 2.5   every reflection page (all residues s) and every level page is
              non-crossing in beta_m, m = 1..8 (stack sweep; also all pairs for m <= 5).
  Lemma 2.3   for the graphs G_{m,S,h,lambda} of Theorem A (m = 1..6, 64m random
              residues, h = ceil(log2(65m)), random injective lambda): the graph is simple
              with (2^(h+1)-1)|B_m| vertices, and the order omega with the colouring of
              Section 2.3 is a 3-stack layout.  Controls: without reversing the odd
              depths, or with page colour kappa(lambda) instead of kappa(lambda)+1, some
              colour class has a crossing.
  Lemma 3.1   on smaller trees of copies (few reflection pages and level pages, h = 2..3)
  Lemma 3.2   with many vertex orders and a valid queue assignment for each (an edge's
              queue is the length of the longest chain of edges nested around it): for
              every page, (a) disjoint edges with equal records keep the order of their
              root copies, (b) (p,u,v) and (p,v,u) have different records, (c) the record
              of (p,v,u) is the reversed record of (p,u,v) with directions flipped; and
              Y = rank of the root copies, C_i = record of (i, x, s_i - x) (special colour
              for fixed points) satisfy constraints 1, 2 and 3 of Section 1, and
              constraint 4 in the sharper form |support at level j| <= 2 M_j 2^j, M_j the
              number of records occurring on level page j (the proof of Lemma 3.2 shows
              this; it implies constraint 4 with K = (2q)^(2h+1) + 1).  Control: putting
              all edges in one queue (not a queue layout) produces violations.
              On three tiny trees of copies (h = 1) the same is checked for all valid
              queue assignments with few queues (enumerated, at most 5000 per order).
  Lemmas 3.3-3.5 (Section 3.4) the arithmetic of Lemma 3.5 (number of colours is
              polynomial) for q' = 1..6, m from m_1 to m_1 + 2000 and m = 2^k >= m_1, k <= 400.

The tests of Section 3 use a shorter list of residues than the 64m of Theorem A; the
proofs of Lemmas 3.1 and 3.2 do not depend on the length of the list.

Run: python3 part1_graphs.py      (standard library only; running times in output/timings.txt)
"""
import itertools
import math
import random
import time
from collections import defaultdict

rnd = random.Random(2026)


# ---------------------------------------------------------------- tree (Section 2.3)

def sz(k):
    return 2 ** (k + 1) - 1


def pre(word, h):
    """pre_h(x nu') = 1 + x sz(h-1) + pre_(h-1)(nu'), pre(empty) = 0."""
    p = 0
    for x in word:
        p += 1 + x * sz(h - 1)
        h -= 1
    return p


def words(h):
    out = [()]
    for k in range(1, h + 1):
        out += list(itertools.product((0, 1), repeat=k))
    return out


def kappa(word):
    return (2 + len(word) + sum(word)) % 3


def check_lemma_21_22():
    ok = True
    for h in range(0, 8):
        W = words(h)
        P = {w: pre(w, h) for w in W}
        ok &= len(set(P.values())) == len(W)                       # (c)
        for nu in W:
            if len(nu) < h:
                for x in (0, 1):                                    # (b)
                    ok &= P[nu + (x,)] == P[nu] + 1 + x * sz(h - len(nu) - 1)
            if h <= 6:
                for ka in W:                                        # (a)
                    isprefix = ka[:len(nu)] == nu
                    ok &= isprefix == (P[nu] <= P[ka] < P[nu] + sz(h - len(nu)))
    print(f"Lemma 2.1 (a) for h <= 6, (b), (c) for h <= 7: {ok}")
    ok2 = True
    npairs = 0
    for h in range(1, 6):
        W = [w for w in words(h) if len(w) >= 1]
        P = {w: pre(w, h) for w in words(h)}
        for a in W:
            nu, x = a[:-1], a[-1]
            for b in W:
                mu, y = b[:-1], b[-1]
                if kappa(a) != kappa(b) or (mu, y) == (nu, x):
                    continue
                npairs += 1
                if mu in (nu, a) or b in (nu, a):
                    ok2 = False
                lo, hi = P[nu], P[a]
                if (lo < P[mu] < hi) != (lo < P[b] < hi):
                    ok2 = False
    print(f"Lemma 2.2 for h <= 5 ({npairs} pairs): {ok2}")
    return ok and ok2


# ---------------------------------------------------------------- base set (Section 2.2)

def beta_prefix(m, t, w):
    return 2 ** m + (2 ** t - 2) + (2 ** t - 1 - w)


def refl_page(m, s):
    n = 2 ** m
    return sorted({(min(x, (s - x) % n), max(x, (s - x) % n)) for x in range(n) if (s - x) % n != x})


def level_page(m, t):
    n = 2 ** m
    return [(x, beta_prefix(m, t, x >> (m - t))) for x in range(n)]


def noncrossing_sweep(iv):
    """iv: list of (a, b), a < b.  True iff no two intervals cross (shared ends allowed)."""
    starts, ends = defaultdict(list), defaultdict(list)
    for i, (a, b) in enumerate(iv):
        starts[a].append(i)
        ends[b].append(i)
    st = []
    for p in sorted(set(starts) | set(ends)):
        for i in sorted(ends.get(p, []), key=lambda i: -iv[i][0]):
            if not st or st[-1] != i:
                return False
            st.pop()
        for i in sorted(starts.get(p, []), key=lambda i: -iv[i][1]):
            st.append(i)
    return True


def crosses(e, f):
    (a, b), (c, d) = sorted(e), sorted(f)
    return a < c < b < d or c < a < d < b


def noncrossing_brute(iv):
    return not any(crosses(e, f) for e, f in itertools.combinations(iv, 2))


def check_lemma_24_25():
    ok = True
    for m in range(1, 11):
        vals = list(range(2 ** m)) + [beta_prefix(m, t, w) for t in range(1, m + 1) for w in range(2 ** t)]
        ok &= len(set(vals)) == len(vals) and max(vals) < 3 * 2 ** m
    print(f"Lemma 2.4 for m = 1..10: {ok}")
    ok2 = True
    for m in range(1, 9):
        pages = [refl_page(m, s) for s in range(2 ** m)] + [level_page(m, t) for t in range(1, m + 1)]
        for pg in pages:
            ok2 &= noncrossing_sweep(pg)
            if m <= 5:
                ok2 &= noncrossing_brute(pg)
    print(f"Lemma 2.5 for m = 1..8, all residues and levels (all pairs also checked for m <= 5): {ok2}")
    return ok and ok2


# ---------------------------------------------------------------- tree of copies (2.1, 2.3)

class TreeOfCopies:
    def __init__(self, m, pages, h, leaf_of_page):
        """pages: list of (kind, param, edges) with edges as pairs of base indices (beta values)."""
        self.m, self.n, self.h = m, 2 ** m, h
        self.Nb = 3 * 2 ** m - 2                 # |B_m|; beta is a bijection onto 0..Nb-1
        self.Npos = 3 * 2 ** m                   # N of Lemma 2.3 (any bound on beta works)
        self.W = words(h)
        self.pre = {w: pre(w, h) for w in self.W}
        self.pages = pages
        self.leaf = leaf_of_page
        assert len(set(leaf_of_page)) == len(leaf_of_page)

    def vid(self, word, b):
        return self.pre[word] * self.Nb + b

    def edges(self, page_colour_shift=1):
        E = []
        for w in self.W:
            if len(w) < self.h:
                for x in (0, 1):
                    c = kappa(w + (x,))
                    for b in range(self.Nb):
                        E.append((self.vid(w, b), self.vid(w + (x,), b), c))
        for (kind, prm, pe), lf in zip(self.pages, self.leaf):
            c = (kappa(lf) + page_colour_shift) % 3
            for (u, v) in pe:
                if u != v:
                    E.append((self.vid(lf, u), self.vid(lf, v), c))
        return E

    def omega(self, reverse_odd=True):
        pos = [0] * (len(self.W) * self.Nb)
        for w in self.W:
            for b in range(self.Nb):
                o = self.Npos - 1 - b if (reverse_odd and len(w) % 2 == 1) else b
                pos[self.vid(w, b)] = self.pre[w] * self.Npos + o
        return pos


def concrete_graph(m, seed):
    r = random.Random(seed)
    n = 2 ** m
    S = [r.randrange(n) for _ in range(64 * m)]
    pages = [('refl', s, refl_page(m, s)) for s in S] + [('level', t, level_page(m, t)) for t in range(1, m + 1)]
    h = math.ceil(math.log2(65 * m)) if m > 0 else 0
    while 2 ** h < 65 * m:
        h += 1
    leaves = list(itertools.product((0, 1), repeat=h))
    r.shuffle(leaves)
    return TreeOfCopies(m, pages, h, leaves[:len(pages)])


def three_stack_ok(T, reverse_odd=True, page_colour_shift=1, brute=False):
    E = T.edges(page_colour_shift)
    pos = T.omega(reverse_odd)
    keys = set()
    simple = True
    for (u, v, _) in E:
        k = (min(u, v), max(u, v))
        simple &= u != v and k not in keys
        keys.add(k)
    injective = len(set(pos)) == len(pos)
    res = []
    for c in range(3):
        iv = [tuple(sorted((pos[u], pos[v]))) for (u, v, cc) in E if cc == c]
        ok = noncrossing_sweep(iv)
        if brute:
            assert ok == noncrossing_brute(iv)
        res.append(ok)
    return simple, injective, len(pos), len(E), res


def check_lemma_23():
    ok = True
    for m in range(1, 7):
        T = concrete_graph(m, 100 + m)
        simple, inj, V, E, res = three_stack_ok(T)
        vc = V == (2 ** (T.h + 1) - 1) * (3 * 2 ** m - 2)
        ok &= simple and inj and vc and all(res)
        print(f"Lemma 2.3, G_m with m={m}: h={T.h}, pages={len(T.pages)}, vertices={V}, edges={E}, simple={simple}, "
              f"vertex count as in Theorem A={vc}, omega injective={inj}, no crossing in colours 0,1,2: {res}")
    for m in (2, 3):
        T = concrete_graph(m, 100 + m)
        print(f"  control m={m}, odd depths not reversed: no crossing per colour {three_stack_ok(T, reverse_odd=False)[4]}")
        print(f"  control m={m}, page colour kappa(leaf): no crossing per colour {three_stack_ok(T, page_colour_shift=0)[4]}")
    # cross-check the sweep against all pairs on a small tree of copies
    pages = [('refl', s, refl_page(3, s)) for s in (1, 5, 6)] + [('level', t, level_page(3, t)) for t in (1, 2)]
    leaves = list(itertools.product((0, 1), repeat=3))
    rnd.shuffle(leaves)
    T = TreeOfCopies(3, pages, 3, leaves[:5])
    r1 = three_stack_ok(T, brute=True)[4]
    r2 = three_stack_ok(T, reverse_odd=False, brute=True)[4]
    print(f"  small tree (m=3, h=3, 5 pages), sweep and all-pairs check agree: layout {r1}, control {r2}")
    return ok


# ---------------------------------------------------------------- queues and records (Section 3)

def min_queue_assignment(iv):
    """queue(e) = (length of the longest chain of intervals strictly nested around e) - 1:
    a valid queue assignment with the least number of queues."""
    order = sorted(range(len(iv)), key=lambda e: (iv[e][0], -iv[e][1]))
    q = [0] * len(iv)
    # O(E^2) in the worst case is too slow; use a sorted sweep with a Fenwick tree on right ends
    M = max(b for _, b in iv) + 2
    tree = [0] * (M + 1)

    def upd(i, v):
        i = M - i
        while i <= M:
            if tree[i] < v:
                tree[i] = v
            i += i & -i

    def qry(i):           # max over inserted intervals with right end > i
        i = M - i - 1
        r = 0
        while i > 0:
            r = max(r, tree[i])
            i -= i & -i
        return r
    k = 0
    while k < len(order):
        k2 = k
        a = iv[order[k]][0]
        while k2 < len(order) and iv[order[k2]][0] == a:
            k2 += 1
        grp = order[k:k2]
        for e in grp:
            q[e] = qry(iv[e][1])
        for e in grp:
            upd(iv[e][1], q[e] + 1)
        k = k2
    return q


def queue_valid(iv, q):
    byq = defaultdict(list)
    for e, k in enumerate(q):
        byq[k].append(iv[e])
    for lst in byq.values():
        lst.sort()
        runmax = -1
        i = 0
        while i < len(lst):
            j = i
            while j < len(lst) and lst[j][0] == lst[i][0]:
                j += 1
            if any(lst[t][1] < runmax for t in range(i, j)):
                return False
            runmax = max([runmax] + [lst[t][1] for t in range(i, j)])
            i = j
    return True


def random_order(T, fam):
    Nb = T.Nb
    perm = list(range(Nb))
    rnd.shuffle(perm)
    if fam == 'random':
        p = list(range(len(T.W) * Nb))
        rnd.shuffle(p)
        return p
    if fam == 'three_stack':
        return T.omega()
    blocks = sorted(T.W, key=lambda w: (len(w), w)) if fam.startswith('bfs') else sorted(T.W, key=lambda w: T.pre[w])
    if fam == 'shuffled_blocks':
        rnd.shuffle(blocks)
    flip = {w: rnd.random() < 0.5 for w in T.W}
    pos = [0] * (len(T.W) * Nb)
    k = 0
    for w in blocks:
        inner = perm[::-1] if (fam == 'pre_randflip' and flip[w]) else perm
        for b in inner:
            pos[T.vid(w, b)] = k
            k += 1
    return pos


ORDERS = 1500
ORDER_FAMILIES = ['random', 'three_stack', 'bfs_same', 'pre_same', 'pre_randflip', 'shuffled_blocks']


def check_records(T, pos, q, E, stats):
    qmap = {(min(u, v), max(u, v)): k for (u, v, _), k in zip(E, q)}
    nq = max(q) + 1
    n, m, h = T.n, T.m, T.h
    root = [pos[T.vid((), x)] for x in range(n)]
    Y = [0] * n
    for r, x in enumerate(sorted(range(n), key=lambda x: root[x])):
        Y[x] = r

    def path(lf, u, v):
        return [T.vid(lf[:k], u) for k in range(h + 1)] + [T.vid(lf[:k], v) for k in range(h, -1, -1)]

    def record(P):
        return tuple((qmap[(min(a, b), max(a, b))], pos[b] > pos[a]) for a, b in zip(P, P[1:]))

    def bump(k, v=1):
        stats[k] = stats.get(k, 0) + v
    for (kind, prm, pe), lf in zip(T.pages, T.leaf):
        if kind == 'refl':
            s = prm
            dirs = [(x, (s - x) % n) for x in range(n) if (s - x) % n != x]
        else:
            dirs = [(x, beta_prefix(m, prm, x >> (m - prm))) for x in range(n)]
        recs = {d: record(path(lf, *d)) for d in dirs}
        classes = defaultdict(list)
        for d, r in recs.items():
            classes[r].append(d)
        # Lemma 3.1 (a)
        for cl in classes.values():
            for d1, d2 in itertools.combinations(cl, 2):
                if set(d1) & set(d2):
                    continue
                bump('pairs_31a')
                if (pos[T.vid((), d1[0])] < pos[T.vid((), d2[0])]) != (pos[T.vid((), d1[1])] < pos[T.vid((), d2[1])]):
                    bump('viol_31a')
        if kind == 'refl':
            s = prm
            for (x, y) in dirs:
                bump('pairs_31bc')
                if recs[(x, y)] == recs[(y, x)]:
                    bump('viol_31b')
                if tuple((k, not f) for (k, f) in recs[(x, y)][::-1]) != recs[(y, x)]:
                    bump('viol_31c')
            # Lemma 3.2: colours C(x) = record of (s, x, s-x), special colour for fixed points
            col = {x: recs[(x, (s - x) % n)] if (s - x) % n != x else 'special' for x in range(n)}
            for x, x2 in itertools.permutations(range(n), 2):
                if col[x] == col[x2]:
                    bump('pairs_c2')
                    if Y[x] < Y[x2] and not Y[(s - x) % n] < Y[(s - x2) % n]:
                        bump('viol_constraint2')
                    if col[(s - x) % n] != col[(s - x2) % n]:
                        bump('viol_constraint3')
            ncol = len(set(col.values()))
            if ncol > (2 * nq) ** (2 * h + 1) + 1:
                bump('viol_K')
        else:
            j = prm
            pairs = {(x >> (m - j), Y[x] >> (m - j)) for x in range(n)}
            bump('levels')
            stats['max_support_ratio'] = max(stats.get('max_support_ratio', 0),
                                             len(pairs) / (2 * len(classes) * 2 ** j))
            if len(pairs) > 2 * len(classes) * 2 ** j:
                bump('viol_constraint4')
        stats['max_class'] = max(stats.get('max_class', 0), max(len(c) for c in classes.values()))
    if sorted(Y) != list(range(n)):
        bump('viol_constraint1')
    stats['q_min'] = min(stats.get('q_min', 10 ** 9), nq)
    stats['q_max'] = max(stats.get('q_max', 0), nq)


VIOL = ['viol_31a', 'viol_31b', 'viol_31c', 'viol_constraint1', 'viol_constraint2', 'viol_constraint3',
        'viol_constraint4', 'viol_K']


def fmt(st):
    s = (f"queues {st.get('q_min')}..{st.get('q_max')}, largest record class {st.get('max_class', 0)}, "
         f"pairs tested for 3.1(a) {st.get('pairs_31a', 0)}, for 3.1(b,c) {st.get('pairs_31bc', 0)}, "
         f"same-colour pairs {st.get('pairs_c2', 0)}, largest support/(2 M_j 2^j) {st.get('max_support_ratio', 0):.3f}")
    v = sum(st.get(k, 0) for k in VIOL)
    s += f" | violations {v}"
    if v:
        s += ' (' + ', '.join(f"{k}={st[k]}" for k in VIOL if st.get(k)) + ')'
    return s


def check_section3(norders_per_instance):
    ok = True
    instances = [(2, [1, 2], [1, 2], 2), (2, [0, 3], [2], 2), (3, [1, 4, 6], [1, 2, 3], 3),
                 (3, [5], [3], 1), (4, [3, 10], [2, 4], 2), (4, [0, 7, 9, 13], [1, 3], 3)]
    for (m, R, Jl, h) in instances:
        pages = [('refl', s, refl_page(m, s)) for s in R] + [('level', t, level_page(m, t)) for t in Jl]
        leaves = list(itertools.product((0, 1), repeat=h))
        rnd.shuffle(leaves)
        T = TreeOfCopies(m, pages, h, leaves[:len(pages)])
        E = T.edges()
        st = {}
        norders = 0
        for t in range(norders_per_instance):
            fam = ORDER_FAMILIES[t % len(ORDER_FAMILIES)]
            pos = random_order(T, fam)
            iv = [tuple(sorted((pos[u], pos[v]))) for (u, v, _) in E]
            q = min_queue_assignment(iv)
            assert queue_valid(iv, q)
            check_records(T, pos, q, E, st)
            norders += 1
        ok &= not any(st.get(k) for k in VIOL)
        print(f"Lemmas 3.1, 3.2: m={m} residues {R} levels {Jl} h={h}, {len(E)} edges, {norders} orders: {fmt(st)}")
    # control: one queue for everything is not a queue layout
    m, R, Jl, h = 3, [1, 4, 6], [1, 2, 3], 3
    pages = [('refl', s, refl_page(m, s)) for s in R] + [('level', t, level_page(m, t)) for t in Jl]
    T = TreeOfCopies(m, pages, h, list(itertools.product((0, 1), repeat=h))[:len(pages)])
    E = T.edges()
    st = {}
    for t in range(60):
        pos = random_order(T, ORDER_FAMILIES[2 + t % 4])
        check_records(T, pos, [0] * len(E), E, st)
    print(f"  control, all edges in one queue (invalid): {fmt(st)}")
    return ok


def nests(e, f):
    (a, b), (c, d) = sorted(e), sorted(f)
    return a < c < d < b or c < a < b < d


def all_assignments(iv, qcap):
    """All valid queue assignments with at most qcap queues, labels in canonical form."""
    ne = len(iv)
    conflict = [[nests(iv[i], iv[j]) for j in range(ne)] for i in range(ne)]
    q = [None] * ne

    def rec(i, used):
        if i == ne:
            yield list(q)
            return
        for k in range(min(used + 1, qcap)):
            if all(not (q[j] == k and conflict[i][j]) for j in range(i)):
                q[i] = k
                yield from rec(i + 1, max(used, k + 1))
        q[i] = None
    yield from rec(0, 0)


def check_exhaustive(norders, extra, cap):
    """Tiny tree of copies; for random orders, every valid queue assignment with at most
    (least number of queues + extra) queues."""
    ok = True
    for (m, R, Jl, h) in [(1, [1], [1], 1), (2, [1], [2], 1), (2, [0], [1], 1)]:
        pages = [('refl', s, refl_page(m, s)) for s in R] + [('level', t, level_page(m, t)) for t in Jl]
        T = TreeOfCopies(m, pages, h, [(0,), (1,)][:len(pages)])
        E = T.edges()
        st = {}
        nass = ntrunc = 0
        for t in range(norders):
            pos = random_order(T, ORDER_FAMILIES[t % len(ORDER_FAMILIES)])
            iv = [tuple(sorted((pos[u], pos[v]))) for (u, v, _) in E]
            qmin = max(min_queue_assignment(iv)) + 1
            cnt = 0
            for q in all_assignments(iv, qmin + extra[m]):
                cnt += 1
                if cnt > cap:
                    ntrunc += 1
                    break
                nass += 1
                check_records(T, pos, q, E, st)
        ok &= not any(st.get(k) for k in VIOL)
        print(f"Lemmas 3.1, 3.2, all queue assignments: m={m} residues {R} levels {Jl} h={h}, {len(E)} edges, "
              f"{norders} orders, all valid assignments with <= qmin+{extra[m]} queues, at most {cap} per order "
              f"({nass} assignments; {ntrunc} orders reached the cap): {fmt(st)}")
    return ok


def check_colours_poly():
    ok = True
    for qq in range(1, 7):
        e = 2 * qq
        c = 2 * e + 2
        m1 = 2 ** e * 130 ** (2 * e) + 2
        ms = list(range(m1, m1 + 2001)) + [2 ** k for k in range(1, 401) if 2 ** k >= m1]
        for m in ms:
            h = (65 * m - 1).bit_length()        # least h with 65m <= 2^h
            assert 2 ** h >= 65 * m and (h == 0 or 2 ** (h - 1) < 65 * m)
            ok &= (2 * qq) ** (2 * h + 1) + 1 <= m ** c
    print(f"Lemma 3.5 (Section 3.4): (2q')^(2h+1)+1 <= m^c with c = 2e+2, e = 2q', for q' = 1..6 and the "
          f"tested m >= m_1: {ok}")
    return ok


def main():
    t0 = time.time()
    ok = check_lemma_21_22()
    ok &= check_lemma_24_25()
    ok &= check_lemma_23()
    print(f"  [{time.time() - t0:.0f}s]")
    ok &= check_section3(norders_per_instance=ORDERS)
    ok &= check_exhaustive(norders=60, extra={1: 1, 2: 0}, cap=5000)
    ok &= check_colours_poly()
    print(f"\nAll checks pass: {ok}   [{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
