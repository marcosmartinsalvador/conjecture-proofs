"""Independent test that goes round GGG Proposition 6.19: count the points of the open
tilted Richardson variety over F_q directly from its definition by rank conditions
(GGG Definition 4.1) and compare with the path formula of Conjecture 6.23 (and with the
recurrences).

  T°_{u,v,a} = { flags F : rank_{[a_k,i)_c}(F_k) = #(u[k] ∩ [a_k,i)_c) and
                           rank_{[i,a_k)_c}(F_k) = #(v[k] ∩ [i,a_k)_c) for all i, k },
  R^tilt_{u,v}(q) = # T°_{u,v,a}(F_q) for any a with u <=_a v.

Every flag in F_q^n is listed once (q prime). For a flag, a column k and a start r the
rank conditions say: the rows at which the rank of the first k columns jumps, reading
the rows in the order r, r+1, ..., r-1, are u[k]; reading them backwards they are v[k].

usage: python3 rv_points.py n q
"""
import sys, itertools
from rv_core import *

n = int(sys.argv[1])
q = int(sys.argv[2])
assert q in (2, 3, 5, 7, 11, 13)
G = QBG(n)
P = G.P
inv_mod = {x: pow(x, q - 2, q) for x in range(1, q)}


def flags():
    """one matrix (list of n columns) for every complete flag of F_q^n"""
    for p in itertools.permutations(range(n)):
        free = []
        for k in range(n):
            free.append([r for r in range(p[k]) if r not in p[:k]])
        nfree = sum(len(f) for f in free)
        for vals in itertools.product(range(q), repeat=nfree):
            it = iter(vals)
            cols = []
            for k in range(n):
                c = [0] * n
                c[p[k]] = 1
                for r in free[k]:
                    c[r] = next(it)
                cols.append(c)
            yield cols


def jump_rows(rows, order):
    """rows: dict row index -> vector (length k). Returns the set of row indices (as
    1-indexed values) at which the rank of the set of rows read so far goes up."""
    basis = []  # list of (pivot, vector)
    out = []
    for r in order:
        v = list(rows[r])
        for (pv, b) in basis:
            if v[pv]:
                c = v[pv]
                v = [(x - c * y) % q for x, y in zip(v, b)]
        pv = next((i for i, x in enumerate(v) if x), None)
        if pv is not None:
            iv = inv_mod[v[pv]]
            v = [(x * iv) % q for x in v]
            basis.append((pv, v))
            out.append(r + 1)
    return frozenset(out)


count = {}
nflags = 0
for cols in flags():
    nflags += 1
    # table[k][r] = (U, V): jump sets of the first k+1 columns, rows read from r
    table = []
    for k in range(1, n + 1):
        rows = {r: [cols[c][r] for c in range(k)] for r in range(n)}
        tk = {}
        for r in range(n):
            order = [(r + t) % n for t in range(n)]
            tk[r + 1] = (jump_rows(rows, order), jump_rows(rows, order[::-1]))
        table.append(tk)

    # all (a, u, v) with this flag in T°_{u,v,a}: the sets must be nested
    def rec(k, a, U, V, useq, vseq):
        if k == n:
            key = (tuple(a), tuple(useq), tuple(vseq))
            count[key] = count.get(key, 0) + 1
            return
        for r in range(1, n + 1):
            U2, V2 = table[k][r]
            if U < U2 and V < V2:
                (x,) = U2 - U
                (y,) = V2 - V
                rec(k + 1, a + [r], U2, V2, useq + [x], vseq + [y])

    rec(0, [], frozenset(), frozenset(), [], [])

expected_flags = 1
for k in range(1, n + 1):
    expected_flags *= (q ** k - 1) // (q - 1)
assert nflags == expected_flags, (nflags, expected_flags)


def ev(p):
    return sum(c * q ** i for i, c in enumerate(p))


recu = Rec()
lex = lex_ordering(n)
path_val = {}
for u in P:
    for v in P:
        path_val[(u, v)] = ev(z_to_q(interval_graph_pathsum(G, u, v, lex), G.l(u, v)))

bad_path = bad_rec = not_le = 0
seen = set()
for (a, u, v), c in count.items():
    if not le_a(u, v, a):
        not_le += 1          # GGG Theorem 4.x: nonempty implies u <=_a v
        continue
    seen.add((a, u, v))
    if c != path_val[(u, v)]:
        bad_path += 1
    aa = some_a(u, v)
    if c != ev(recu.R(u, v, aa)):
        bad_rec += 1
# every (u,v) must have been met for the sequences a built as in GGG Theorem 3.12,
# and, when n <= 4, for every a with u <=_a v
missing = 0
triples = 0
for u in P:
    for v in P:
        if n <= 4:
            As = [a for a in itertools.product(range(1, n + 1), repeat=n) if le_a(u, v, a)]
        else:
            As = {some_a(u, v, min), some_a(u, v, max)}
        for a in As:
            triples += 1
            if (a, u, v) not in seen:
                if path_val[(u, v)] != 0:
                    missing += 1
print(f"n={n} q={q}: flags={nflags}; nonempty (a,u,v)={len(count)}; "
      f"with u not <=_a v: {not_le}; point count != path formula: {bad_path}; "
      f"point count != recurrences: {bad_rec}; triples (u,v,a) required: {triples}, "
      f"of which empty although the formula is nonzero: {missing}")
