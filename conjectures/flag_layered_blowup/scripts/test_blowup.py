#!/usr/bin/env python3
"""Check Theorem 1 of PROOF.md (the blow-up) from the definitions on many bases.

  python3 test_blowup.py            small cases (under a minute)
  python3 test_blowup.py big        also two large families of triples: 199,317 members
                                    with layers/vertices = 1.196, and 1,999,525 members
                                    with layers/vertices = 1.345 (a few minutes, several
                                    GB of memory)

For a base with n vertices, f members of size q and t layers, and class size s, the
blow-up must be a flag 1-layered family of (q+1)-sets with n*s + f vertices and
s*(t + q - 1) - q + 1 layers.
"""
import sys, random
from families import check, blowup, cone, graph_family, size, K4


def fam(rows):
    return [[frozenset(int(c) for c in w) for w in row] for row in rows]

BASES = {
    "K4 (4 layers)": K4,
    "rank 2, 5 vertices, 5 layers": fam([['01', '02'], ['03', '04', '12'], ['13', '24'], ['14', '23'], ['34']]),
    "rank 2, 6 vertices, 7 layers": fam([['01'], ['02', '12'], ['05', '14', '23'], ['04', '13', '25'], ['03', '15', '24'], ['35', '45'], ['34']]),
    "rank 2, 7 vertices, 8 layers": fam([['01'], ['02', '12'], ['03', '04', '16', '25'], ['06', '13', '14', '15', '26'], ['05', '23', '24', '56'], ['35', '46'], ['36', '45'], ['34']]),
    "rank 3, 5 vertices, 4 layers": fam([['012'], ['013', '024', '124'], ['014', '023', '123'], ['134']]),
    "rank 3, 6 vertices, 6 layers": fam([['012'], ['013', '025', '124'], ['014', '024', '035', '123', '245'], ['015', '023', '034', '125', '135', '145', '234'], ['045', '134', '235'], ['345']]),
    "rank 1, 5 singletons": [[frozenset([v])] for v in range(5)],
    "rank 1, two singletons in a layer": [[frozenset([0]), frozenset([1])], [frozenset([2])]],
    "path with 4 edges": fam([['01'], ['12'], ['23'], ['34']]),
    "cone over K4": cone(K4, 1),
    "double cone over K4": cone(K4, 2),
}
for B, T in ((2, 5), (2, 12), (3, 9), (3, 20), (4, 13)):
    BASES["graph_family(B=%d, T=%d)" % (B, T)] = graph_family(B, T)

bad = 0
def run(name, base, s, limit=400000):
    global bad
    n, f, t = size(base)
    q = len(next(iter(base[0])))
    if f * s ** q > limit:
        return
    L = blowup(base, s)
    m, ff, lay = size(L)
    res = check(L, flag=True)
    good = (res == "ok" and m == n * s + f and lay == s * (t + q - 1) - q + 1 and ff == f * s ** q)
    if not good:
        bad += 1
    print("%-34s s=%d: %5d vertices, %6d members, %4d layers (conjectured bound %4d)  %s%s" % (
        name, s, m, ff, lay, m - (q + 1) + 1, res, "" if good else "   <-- FAIL"), flush=True)

for name, base in BASES.items():
    r = check(base, flag=False)
    if r != "ok":
        bad += 1
        print("base %s is not 1-layered: %s" % (name, r))
        continue
    for s in (1, 2, 3, 4, 6, 7):
        run(name, base, s)

# random bases: random 1-layered families of 2-sets and 3-sets found by rejection
random.seed(1)
import itertools
found = 0
tries = 0
while found < 60 and tries < 200000:
    tries += 1
    q = random.choice((2, 2, 3))
    n = random.randint(q + 1, 7)
    t = random.randint(2, 5)
    sets = [frozenset(c) for c in itertools.combinations(range(n), q)]
    random.shuffle(sets)
    if len(sets) < t:
        continue
    sets = sets[:random.randint(t, min(len(sets), 3 * t))]
    lay = [[] for _ in range(t)]
    for F in sets:
        lay[random.randrange(t)].append(F)
    if check(lay, flag=False) != "ok":
        continue
    found += 1
    for s in (2, 3):
        L = blowup(lay, s)
        nn, f, tt = size(lay)
        m, ff, ll = size(L)
        res = check(L, flag=True)
        if not (res == "ok" and m == nn * s + f and ll == s * (tt + q - 1) - q + 1):
            bad += 1
            print("random base FAIL:", lay, s, res)
print("random 1-layered bases tested: %d (each with s = 2, 3)" % found)

# controls: the checker must reject these
c1 = check(K4, flag=True)                       # K4 is not flag
broken = blowup(K4, 3)
broken[0], broken[5] = broken[5], broken[0]     # swap two layers: intervals break
c2 = check(broken, flag=True)
print("controls (must not be ok):", repr(c1), "|", repr(c2))
if c1 == "ok" or c2 == "ok":
    bad += 1

if len(sys.argv) > 1 and sys.argv[1] == "big":
    for B, T, s in ((3, 71, 29), (4, 151, 55)):
        base = graph_family(B, T)
        n, f, t = size(base)
        L = blowup(base, s)
        m, ff, lay = size(L)
        res = check(L, flag=True)
        print("graph_family(B=%d, T=%d), s=%d: %d vertices, %d members, %d layers, layers/vertices = %.4f  %s" % (B, T, s, m, ff, lay, lay / m, res), flush=True)
        if res != "ok" or m != n * s + f or lay != s * (t + 1) - 1:
            bad += 1

print("ALL OK" if not bad else "%d FAILURES" % bad)
