#!/usr/bin/env python3
"""Layered families used in conjectures/flag_layered_blowup/PROOF.md.

Plain Python 3, no packages.  Everything is checked from the definitions:

  check(layers, flag)  ->  "ok" or a reason
      layers: list of lists of frozensets (the members of layer 0, 1, ...).
      Checks: every layer nonempty; all members have the same size r and are
      distinct; for every nonempty set S contained in a member, the layers that
      have a member containing S form an interval; and, if flag is True, no
      member lies in an (r+1)-clique of the graph of pairs that occur together
      in a member (the definition of "flag" in arXiv:2611.08071, Section 7).

  blowup(layers, s)    ->  layers of the blow-up of PROOF.md, Theorem 1
  graph_family(B, T)   ->  the rank-2 family of PROOF.md, Proposition 2
"""
import itertools, sys


def check(layers, flag=True):
    seen = {}
    r = None
    for t, Lt in enumerate(layers):
        if not Lt:
            return "empty layer %d" % t
        for F in Lt:
            if r is None:
                r = len(F)
            if len(F) != r:
                return "members of different sizes"
            if F in seen:
                return "member twice"
            seen[F] = t
    # layers of every nonempty subset of a member
    where = {}
    for F, t in seen.items():
        Fs = sorted(F, key=repr)
        for k in range(1, r + 1):
            for S in itertools.combinations(Fs, k):
                where.setdefault(frozenset(S), set()).add(t)
    for S, ts in where.items():
        if max(ts) - min(ts) + 1 != len(ts):
            return "not an interval for %s: %s" % (sorted(S, key=repr), sorted(ts))
    if flag:
        adj = {}
        for F in seen:
            for u in F:
                adj.setdefault(u, set()).update(F - {u})
        for F in seen:
            it = iter(F)
            common = set(adj[next(it)])
            for u in it:
                common &= adj[u]
            common -= F
            if common:
                return "member %s is in a clique with %s" % (sorted(F, key=repr), sorted(common, key=repr)[:3])
    return "ok"


def vertices(layers):
    V = set()
    for Lt in layers:
        for F in Lt:
            V |= F
    return V


def blowup(layers, s):
    """Theorem 1.  Vertices: ('c', v, i) for v a vertex of the base and 0 <= i < s,
    and ('x', E) for E a member of the base.  The member E = {v1..vq} of layer lam and
    the indices i1..iq give the member {('c',v1,i1),..,('c',vq,iq),('x',E)} of layer
    s*lam + i1 + .. + iq."""
    t = len(layers)
    q = len(next(iter(layers[0])))
    out = [[] for _ in range(s * (t - 1) + q * (s - 1) + 1)]
    for lam, Lt in enumerate(layers):
        for E in Lt:
            Es = sorted(E, key=repr)
            lab = ('x', E)
            for ii in itertools.product(range(s), repeat=q):
                F = frozenset([('c', Es[k], ii[k]) for k in range(q)] + [lab])
                out[s * lam + sum(ii)].append(F)
    return out


def cone(layers, k=1):
    """Add k new vertices to every member."""
    apex = frozenset(('apex', j) for j in range(k))
    return [[F | apex for F in Lt] for Lt in layers]


def graph_family(B, T):
    """Proposition 2: a 1-layered family of 2-sets (an edge-coloured graph) with T
    layers.  Vertices ('r', i) (regular) and ('h', k) (hubs), i and k integers.
      {r_i, r_j},      0 < j - i <= 2B-1          colour i + j
      {h_k, r_i},      kB <= i <= kB + B - 1      colour 2i
      {h_k, r_(i+B)},  kB <= i <= kB + B - 2      colour 2i + 1
    Only the edges with colour in 0..T-1 are kept."""
    assert B >= 2 and T >= 1
    w = 2 * B - 1
    layers = [[] for _ in range(T)]
    def put(a, b, c):
        if 0 <= c < T:
            layers[c].append(frozenset((a, b)))
    for i in range(-w - 2, T + w + 2):
        for d in range(1, w + 1):
            put(('r', i), ('r', i + d), 2 * i + d)
    for k in range(-2, T // (2 * B) + 3):
        for i in range(k * B, k * B + B):
            put(('h', k), ('r', i), 2 * i)
        for i in range(k * B, k * B + B - 1):
            put(('h', k), ('r', i + B), 2 * i + 1)
    return layers


def size(layers):
    return len(vertices(layers)), sum(len(Lt) for Lt in layers), len(layers)


K4 = [[frozenset((0, 1))], [frozenset((0, 2)), frozenset((1, 3))],
      [frozenset((0, 3)), frozenset((1, 2))], [frozenset((2, 3))]]

if __name__ == "__main__":
    print("K4 base:", size(K4), check(K4, flag=False))
    L = blowup(K4, 6)
    n, f, t = size(L)
    print("K4 blow-up, s = 6: %d vertices, %d members, %d layers, bound %d: %s" % (n, f, t, n - 3 + 1, check(L)))
