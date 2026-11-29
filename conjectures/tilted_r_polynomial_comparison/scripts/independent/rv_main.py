"""Independent test of Theorem A as a statement: GGG's recurrences (Proposition 6.19,
every i in Des_a(v) tried, several sequences a) against the path sum of Conjecture
6.23 computed in the tilted Bruhat interval graph (the poset [u,v] taken from GGG
Definition 2.20, nothing from PROOF.md), for several reflection orderings.

usage: python3 rv_main.py n            all pairs; n <= 4: all a and all orderings
       python3 rv_main.py n K [seed]   K random pairs
"""
import sys, random, itertools
from rv_core import *

n = int(sys.argv[1])
K = int(sys.argv[2]) if len(sys.argv) > 2 else None
seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
rng = random.Random(seed)
G = QBG(n)
P = G.P

if n <= 4:
    ORD = all_reflection_orderings(n)
    ALLA = list(itertools.product(range(1, n + 1), repeat=n))
else:
    ORD = [lex_ordering(n), lex_ordering(n)[::-1]] + [random_reflection_ordering(n, rng) for _ in range(4)]
    ALLA = None
for o in ORD:
    assert is_reflection_ordering(o, n)

if K is None:
    pairs = [(u, v) for u in P for v in P]
else:
    pairs = [(rng.choice(P), rng.choice(P)) for _ in range(K)]

rec = Rec(check_all_i=True)
mism = 0          # recurrence value != path formula
a_dep = 0         # recurrence value depends on a
ord_dep = 0       # path sum depends on the ordering
n_a = 0
for (u, v) in pairs:
    if ALLA is not None:
        As = [a for a in ALLA if lesssim(u, v, a)]
    else:
        As = {some_a(u, v, min), some_a(u, v, max)}
        for _ in range(3):
            As.add(some_a(u, v, lambda c: rng.choice(sorted(c))))
        As = sorted(As)
    assert As
    n_a += len(As)
    vals = {rec.R(u, v, a) for a in As}
    if len(vals) != 1:
        a_dep += 1
    L = G.l(u, v)
    sums = {interval_graph_pathsum(G, u, v, o) for o in ORD}
    if len(sums) != 1:
        ord_dep += 1
    for pz in sums:
        if z_to_q(pz, L) not in vals or len(vals) != 1:
            mism += 1

print(f"n={n} pairs={len(pairs)} orderings={len(ORD)} (u,v,a) triples={n_a} "
      f"mismatches={mism} a_dependent={a_dep} ordering_dependent={ord_dep} "
      f"rule(3) disagreements between different i={rec.disagreements}")
