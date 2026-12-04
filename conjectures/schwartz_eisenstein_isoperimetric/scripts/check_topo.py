"""Checks for Theorem 1 of ../PROOF.md (f >= 3*h(beta) for every good colouring of T(beta)).

Part 1: for every beta = a + b*alpha with 0 <= a <= b, (a,b) != (0,0), N <= NMAX (primitive or not),
        the graph distance in T(beta) between any two of the three cone points equals h(beta) = a + b.
Part 2: for every stored colouring under ./colourings/ (any json with 'beta' and 'col'; none is included here):
        it is good (tri.py), the crease set K computed here has |K| = tri.py's fold count, every
        vertex has even K-degree, K contains the cone points with both their edges, K is connected,
        every vertex pattern is none/straight/arrow/star, and |K| >= 3*h(beta).
    python3 check_topo.py [NMAX]
"""
import sys, os, json
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from tri import T
from qgraph import Q, hexnorm, U

ALLOWED = set()
ALLOWED.add(frozenset())
for d in range(3):
    ALLOWED.add(frozenset({d, d + 3}))
for e in range(6):
    ALLOWED.add(frozenset({e % 6, (e + 1) % 6, (e + 2) % 6, (e + 4) % 6}))
ALLOWED.add(frozenset(range(6)))
assert len(ALLOWED) == 11


def part1(NMAX):
    n = 0
    for b in range(1, 200):
        for a in range(0, b + 1):
            N = a * a + a * b + b * b
            if N > NMAX:
                continue
            q = Q(a, b)
            nb = q.adj()
            h = a + b
            assert hexnorm((a, b)) == h
            dA = q.bfs(q.A, nb)
            dB = q.bfs(q.B, nb)
            assert dA[q.B] == h and dA[q.C] == h and dB[q.C] == h, (a, b, dA[q.B], dA[q.C], dB[q.C], h)
            n += 1
    print(f'part 1: {n} values of beta (0<=a<=b, N<={NMAX}), cone distances all equal a+b')


def entries(obj):
    if isinstance(obj, dict) and 'col' in obj and 'beta' in obj:
        yield obj
    elif isinstance(obj, dict):
        for v in obj.values():
            yield from entries(v)
    elif isinstance(obj, list):
        for v in obj:
            if isinstance(v, (dict, list)):
                yield from entries(v)


def check_col(a, b, col, tr=None, q=None):
    tr = tr or T(a, b)
    q = q or Q(a, b)
    assert len(col) == 2 * tr.N and tr.good(col)
    K = q.creases_from_colouring(col, lambda p: tr.fid[tr.canon(p)])
    assert len(K) == tr.folds(col), (len(K), tr.folds(col))
    for i in range(len(q.verts)):
        pat = frozenset(d for d in range(6) if q.inc[i][d] in K)
        if i in q.cone:
            assert set(q.inc[i]) <= K
        else:
            assert pat in ALLOWED, (a, b, i, sorted(pat))
    deg = {}
    for e in K:
        for v in q.ends[e]:
            deg[v] = deg.get(v, 0) + 1
    assert all(x % 2 == 0 for x in deg.values())
    nb = {}
    for e in K:
        i, j = q.ends[e]
        nb.setdefault(i, []).append(j)
        nb.setdefault(j, []).append(i)
    seen = {q.A}
    st = [q.A]
    while st:
        v = st.pop()
        for w in nb.get(v, []):
            if w not in seen:
                seen.add(w)
                st.append(w)
    assert seen == set(nb), 'K not connected'
    h = hexnorm((a, b))
    assert len(K) >= 3 * h
    return len(K), h


def part2():
    roots = [os.path.join(HERE, 'colourings')]
    n = 0
    tight = []
    cache = {}
    for root in roots:
        for d, _, fs in sorted(os.walk(root)):
            for f in sorted(fs):
                if not f.endswith('.json'):
                    continue
                p = os.path.join(d, f)
                try:
                    obj = json.load(open(p))
                except Exception:
                    continue
                for e in entries(obj):
                    if not e.get('col'):
                        continue
                    a, b = e['beta']
                    if (a, b) not in cache:
                        cache[(a, b)] = (T(a, b), Q(a, b))
                    tr, q = cache[(a, b)]
                    fo, h = check_col(a, b, e['col'], tr, q)
                    n += 1
                    if fo == 3 * h:
                        tight.append((a, b, fo))
    print(f'part 2: {n} stored colourings: all good, K even, connected, through the cone points, local patterns allowed, folds >= 3h')
    print('  cases with folds == 3h:', sorted(set(tight)))


if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    part1(NMAX)
    part2()
