"""End-to-end tests, including actual vertex splitting on the smaller examples."""
from collections import Counter, defaultdict, deque
from itertools import combinations
from sys import argv

from assembly import System, part
from blocks import assemble_blocks, verify_blocks
from verify import SIGNS


def check_table(k, sizes, weight, words, signs):
    assert [sum(n for v, n in weight.items() if part(v) == i)
            for i in range(3)] == list(sizes)
    assert min(weight.values()) >= 0
    expected = Counter({frozenset((u, v)): weight[u]*weight[v]
                        for u, v in combinations(weight, 2) if part(u) != part(v)})
    actual = Counter()
    for word, n in words.items():
        assert type(n) is int and n > 0
        assert len(word) == len(set(word)) == 2*k+1
        for i, v in enumerate(word):
            u, w = word[i-1], word[(i+1) % len(word)]
            assert part(u) != part(v)
            assert signs[v[0], u[0]] != signs[v[0], w[0]]
            actual[frozenset((u, v))] += n
    assert actual == expected


# Augmenting paths as in ../tripartite_c5/construct.py.
def matching(adj):
    """Match every left vertex by augmenting paths. adj[u][v] holds parallel edges."""
    right = {}
    for start in adj:
        queue = deque([start])
        prev = {start: None}
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in right:
                    while True:
                        right[v] = u
                        if u == start:
                            break
                        u, v = prev[u]
                    break
                other = right[v]
                if other not in prev:
                    prev[other] = u, v
                    queue.append(other)
            else:
                continue
            break
        else:
            raise ValueError("No augmenting path")
    return right.items()


def split(weight, words, signs):
    """Section 1. Final vertices are triples (type, clone, vertex)."""
    cycles = [list(w) for w in words.elements()]
    for group, size in weight.items():
        adj = defaultdict(lambda: defaultdict(list))
        used = Counter()

        def temporary(v):
            index = used[v] // size
            used[v] += 1
            return v, index

        for c in cycles:
            if group not in c:
                continue
            j = c.index(group)
            a, b = c[j-1], c[(j+1) % len(c)]
            if signs[group[0], a[0]] == "1":
                a, b = b, a
            adj[temporary(a)][temporary(b)].append((c, j))
        assert all(n % size == 0 for n in used.values())
        for i in range(size):
            for v, u in matching(adj):
                cycle, j = adj[u][v].pop()
                cycle[j] = (*group, i)
                if not adj[u][v]:
                    del adj[u][v]
        assert not any(adj.values())
    return cycles


def check_split(k, weight, words, signs):
    vertices = [(*g, j) for g, n in weight.items() for j in range(n)]
    expected = {frozenset((u, v)) for u, v in combinations(vertices, 2)
                if part(u) != part(v)}
    cycles = split(weight, words, signs)
    for cycle in cycles:
        assert len(cycle) == len(set(cycle)) == 2*k+1
        for i, v in enumerate(cycle):
            expected.remove(frozenset((v, cycle[i-1])))
    assert not expected
    return len(cycles)


def test_blocks():
    verify_blocks()
    total = cases = 0
    for k in range(4, 12):
        m = (k-1)//2
        # Test all small quotients, including reordered singleton profiles.
        for a in range(1, 7):
            for b in range(a, 10):
                for c in range(b, 14):
                    if c*(a+b) > 2*k*a*b or (a*b+a*c+b*c) % (2*k+1):
                        continue
                    sizes = tuple(4*m*v for v in (a, b, c))
                    args = assemble_blocks(k, m, sizes)
                    check_table(k, sizes, *args)
                    cases += 1
                    if a == 1 or (k == 4 and b < 6):
                        total += check_split(k, *args)
    print(f"Checked {cases} common-divisor tables and split examples with {total} cycles.")


def test_large(k):
    system = System(k)
    signs = {(t, u): SIGNS[t][u] for t in range(12) for u in range(12)}
    r = 2*10**9*k**8
    length = 2*k+1
    a = (r//length+2)*length
    # Extreme ratio, interior, and equality with distinct sizes.
    cases = [(r+1, (2*k-1)*(r+1), (2*k-1)*(r+1)),
             (a, a+38*length, a+48*length+4),
             (6*a, 12*a, 8*k*a)]
    for sizes in cases:
        weight, words = system.assemble(sizes)
        check_table(k, sizes, weight, words, signs)
    if k == 4:
        sizes = (40, 280, 280)
        args = system.assemble(sizes)
        check_table(k, sizes, *args, signs)
        print(f"Split an exact packet example into {check_split(k, *args, signs)} cycles.")
    print(f"Length {length} passed {len(cases)} large tests.")


if __name__ == "__main__":
    test_blocks()
    for k in ((4, 5, 6, 7, 9, 10) if "--long" in argv else (4, 5, 6, 7)):
        test_large(k)
