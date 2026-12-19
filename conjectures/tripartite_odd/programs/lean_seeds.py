"""Write SeedData.lean (stage 2 of the Lean proof of tripartite_odd) from seeds.json.

Run from the folder of this file:  python3 lean_seeds.py > SeedData.lean
Everything written here is data only. The Lean files that use it prove what they need.
"""
import json
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path

DATA = json.loads(Path(__file__).with_name("seeds.json").read_text())
SG = DATA["sign"]
sig = lambda b, a: SG[b][a] == '1'
tp = lambda a: a // 4
lab = lambda code: [int(c, 16) for c in code]
SQ = [[lab(c) for c in row] for row in DATA["squares"]]
EDGES = [(u, v) for u, v in combinations(range(12), 2) if tp(u) != tp(v)]


def table(k0, i):
    out = []
    for code, n in DATA[str(k0)]["uniform"][i].items():
        out += [lab(code)] * n
    assert len(out) == 64
    return out


def rev(w):
    return [w[0]] + w[:0:-1]


def square(i, t):
    return next(w for w in SQ[i] if t in w and any(x//4 != t//4 and x % 4 // 2 == t % 2 for x in w))


def lap_at(i, b, prev):
    sq = square(i, b)
    p = sq.index(b)
    step = 1 if sig(b, sq[(p+1) % 4]) != sig(b, prev) else -1
    return [sq[(p + step*d) % 4] for d in range(4)]


def vec(w):
    c = Counter()
    for j in range(len(w)):
        c[tuple(sorted((w[j], w[(j+1) % len(w)])))] += 1
    return [c[e] for e in EDGES]


def inverse(rows):
    n = len(rows)
    aug = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)] for i, row in enumerate(rows)]
    for j in range(n):
        i = next(i for i in range(j, n) if aug[i][j])
        aug[j], aug[i] = aug[i], aug[j]
        p = aug[j][j]
        aug[j] = [x / p for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                q = aug[i][j]
                aug[i] = [x - q*y for x, y in zip(aug[i], aug[j])]
    inv = [row[n:] for row in aug]
    assert all(x.denominator == 1 for row in inv for x in row)
    return [[int(x) for x in row] for row in inv]


def forest(k0):
    T = table(k0, 0)
    R = [rev(w) for w in T]
    par, wit, kid = [], [], []
    for u in range(12):
        nb = [v for v in range(12) if tp(v) != tp(u)]
        adj = {v: {} for v in nb}
        for ver, tab in ((0, T), (1, R)):
            for wi, w in enumerate(tab):
                n = len(w)
                for j in range(1, n):
                    if w[(j+1) % n] != u:
                        continue
                    a, c = w[j], w[(j+2) % n]
                    adj[a].setdefault(c, (ver, wi, j, 0))
                    adj[c].setdefault(a, (ver, wi, j, 1))
        pr, done = {}, set()
        for v in nb:
            if v in done:
                continue
            seen, todo = {v}, [v]
            while todo:
                x = todo.pop()
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            best = None
            for rt in sorted(seen):
                dist, p1, dq = {rt: 0}, {rt: rt}, deque([rt])
                while dq:
                    x = dq.popleft()
                    for y in sorted(adj[x]):
                        if y not in dist:
                            dist[y] = dist[x] + 1
                            p1[y] = x
                            dq.append(y)
                if best is None or max(dist.values()) < best[0]:
                    best = (max(dist.values()), p1)
            assert best[0] <= 2
            pr.update(best[1])
            done |= seen
        roots = sorted(v for v in nb if pr[v] == v)
        assert len(roots) == (2 if u < 4 else 1)
        prow = [pr.get(y, y) for y in range(12)]
        wrow = [adj[y][pr[y]] if y in pr and pr[y] != y else (0, 0, 0, 0) for y in range(12)]
        krow = [next(v for v in nb if pr[v] == y and v != y) if y in roots else y for y in range(12)]
        par.append(prow)
        wit.append(wrow)
        kid.append(krow)
    return par, wit, kid


def ty(x):
    return str(x)


def lst(xs, f=str):
    return "[" + ", ".join(f(x) for x in xs) + "]"


def walks(name, k0, ws):
    print(f"def {name}{k0} : List (List Ty) := [")
    print(",\n".join("  " + lst(w) for w in ws))
    print("]\n")


print("import conjectures.tripartite_odd.BlockCheck\n")
print("/-! Data for the theorem on large parts (PROOF.md, section 2): written by `lean_seeds.py`")
print("from `seeds.json`. Data only; nothing is claimed here. -/\n")
print("namespace TripartiteOdd\n")
rows = [sum(1 << b for b in range(12) if SG[a][b] == '1') for a in range(12)]
print("/-- The sign array of section 2: bit `b` of row `a` is the sign type `a` gives type `b`. -/")
print(f"def sgn1L : List ℕ := {lst(rows)}\n")
print("/-- `lapL[i][b][prev]`: the lap of the square assigned to `b` (singleton part `i`),")
print("starting at `b`, whose first step has the sign opposite to the one `b` gives `prev`. -/")
print("def lapL : List (List (List (List Ty))) := [")
out = []
for i in range(3):
    rws = []
    for b in range(12):
        cells = []
        for prev in range(12):
            cells.append(lst(lap_at(i, b, prev)) if tp(b) != i and tp(prev) != tp(b) else "[]")
        rws.append("    [" + ", ".join(cells) + "]")
    out.append("  [\n" + ",\n".join(rws) + "\n  ]")
print(",\n".join(out))
print("]\n")
for k0 in (4, 5):
    seed = DATA[str(k0)]
    TA = table(k0, 0)
    walks("tabAL", k0, TA)
    walks("tabArL", k0, [rev(w) for w in TA])
    walks("tabBL", k0, table(k0, 1))
    walks("tabCL", k0, table(k0, 2))
    walks("mixYL", k0, [rev(lab(c)) for c in seed["mixed"][0]])
    walks("mixZL", k0, [rev(lab(c)) for c in seed["mixed"][1]])
    basis = [lab(c) for c in seed["basis"]]
    idx = [TA.index(w) for w in basis]
    print(f"def basL{k0} : List ℕ := {lst(idx)}\n")
    rws = [EDGES[j] for j in seed["rows"]]
    print(f"def rowsL{k0} : List (Ty × Ty) := {lst(rws, lambda e: f'({e[0]}, {e[1]})')}\n")
    mat = [vec(w) for w in basis]
    A = [[v[j] for v in mat] for j in seed["rows"]]
    inv = inverse(A)
    assert max(sum(abs(x) for x in col) for col in zip(*inv)) == {4: 37, 5: 77}[k0]
    print(f"def binvL{k0} : List (List ℤ) := [")
    print(",\n".join("  " + lst(r) for r in inv))
    print("]\n")
    par, wit, kid = forest(k0)
    print(f"def parL{k0} : List (List Ty) := [")
    print(",\n".join("  " + lst(r) for r in par))
    print("]\n")
    print(f"def kidL{k0} : List (List Ty) := [")
    print(",\n".join("  " + lst(r) for r in kid))
    print("]\n")
    print(f"def witL{k0} : List (List (ℕ × ℕ × ℕ × ℕ)) := [")
    print(",\n".join("  " + lst(r, lambda q: f"({q[0]}, {q[1]}, {q[2]}, {q[3]})") for r in wit))
    print("]\n")
print("end TripartiteOdd")
