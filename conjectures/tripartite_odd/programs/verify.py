"""Finite lemma for odd cycle lengths. Uses only exact standard-library arithmetic."""
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions required, run without -O")

DATA = json.loads(Path(__file__).with_name("seeds.json").read_text())
SIGNS = DATA["sign"]
EDGES = [(u, v) for u, v in combinations(range(12), 2) if u//4 != v//4]


def labels(code):
    return tuple(int(c, 16) for c in code)


def turns(w):
    for i, g in enumerate(w):
        yield w[i-1], g, w[(i+1) % len(w)]


def verify_turns(w):
    for a, b, c in turns(w):
        assert 0 <= b < 12 and a//4 != b//4
        assert SIGNS[b][a] != SIGNS[b][c], w


def vector(w):
    counts = Counter(tuple(sorted((a, b))) for a, b, _ in turns(w))
    return [counts[e] for e in EDGES]


def eliminate(rows):
    """Return rank and, for full square rank, determinant and inverse."""
    n = len(rows)
    aug = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
           for i, row in enumerate(rows)]
    rank, det = 0, 1
    for j in range(len(rows[0])):
        i = next((i for i in range(rank, n) if aug[i][j]), None)
        if i is None:
            continue
        if i != rank:
            aug[rank], aug[i] = aug[i], aug[rank]
            det = -det
        p = aug[rank][j]
        det *= p
        aug[rank] = [x/p for x in aug[rank]]
        for i in range(n):
            if i != rank and aug[i][j]:
                q = aug[i][j]
                aug[i] = [x-q*y for x, y in zip(aug[i], aug[rank])]
        rank += 1
    return rank, det, [row[len(rows[0]):] for row in aug]


def equations(k):
    for g in range(12):
        yield [(1-2*int(SIGNS[g][v if u == g else u])) if g in (u, v) else 0
               for u, v in EDGES]
    for g in range(4):
        yield [(1 if v//4 == 1 else -1) if u == g else 0 for u, v in EDGES]
    yield [1 if u >= 4 else (1-2*k if v < 8 else 0) for u, v in EDGES]


def link_graph(words):
    adj = [{v: set() for v in range(12) if v//4 != g//4} for g in range(12)]
    for w in words:
        for a, b, c in turns(w):
            adj[b][a].add(c)
            adj[b][c].add(a)
    return adj


def check_components(words):
    for g, graph in enumerate(link_graph(words)):
        unseen = set(graph)
        n = 0
        while unseen:
            n += 1
            todo = [unseen.pop()]
            while todo:
                for v in graph[todo.pop()]:
                    if v in unseen:
                        unseen.remove(v)
                        todo.append(v)
        assert n == (2 if g < 4 else 1)


def check_squares():
    assert len(SIGNS) == 12 and len(DATA["squares"]) == 3
    for g, row in enumerate(SIGNS):
        assert len(row) == 12 and set(row) <= set("01")
        bits = [row[i] for i in range(12) if i//4 != g//4]
        assert all(pair in (['0', '1'], ['1', '0']) for pair in
                   (bits[i:i+2] for i in range(0, 8, 2)))
        assert bits[0] != bits[4]
    assert all(len(squares) == 4 for squares in DATA["squares"])
    for i in range(3):
        vec = [0]*48
        for code in DATA['squares'][i]:
            w = labels(code)
            assert len(set(w)) == len(w) == 4
            assert all(a//2 == b//2 for a, b in zip(w[:2], w[2:]))
            verify_turns(w)
            vec = [x+y for x, y in zip(vec, vector(w))]
        assert vec == [int(i not in (u//4, v//4)) for u, v in EDGES]


def verify(k):
    seed = DATA[str(k)]
    assert len(seed["uniform"]) == 3
    for i in range(3):
        vec = [0]*48
        for code, n in seed['uniform'][i].items():
            w = labels(code)
            assert type(n) is int and n > 0
            assert [v//4 for v in w] == [i]+[(i+1)%3, (i+2)%3]*k
            verify_turns(w)
            vec = [x+n*y for x, y in zip(vec, vector(w))]
        assert vec == [4 if i in (u//4, v//4) else 4*(2*k-1) for u, v in EDGES]
    for side in (1, 2):
        for a in range(4):
            w = labels(seed['mixed'][side-1][a])
            assert w[3] == a
            assert [v//4 for v in w] == [0, side, 3-side, 0, 3-side]+[side, 3-side]*(k-2)
            verify_turns(w)

    assert eliminate(list(equations(k)))[0] == 17
    assert len(seed['basis']) == len(seed['rows']) == 31
    assert set(seed['basis']) <= set(seed['uniform'][0])
    basis = [labels(code) for code in seed['basis']]
    check_components(basis)
    mat = [vector(w) for w in basis]
    assert all(0 <= j < 48 for j in seed['rows'])
    rank, det, inv = eliminate([[v[j] for v in mat] for j in seed['rows']])
    norm = max(sum(abs(x) for x in col) for col in zip(*inv))
    assert rank == 31 and det == -1 and norm == {4: 37, 5: 77}[k]
    print(f"Length {2*k+1}: rank 31, minor {det}, inverse column norm {norm}. "
          "Uniform tables, links and marked turns OK.")
    return inv


if __name__ == "__main__":
    check_squares()
    for k in (4, 5):
        verify(k)
