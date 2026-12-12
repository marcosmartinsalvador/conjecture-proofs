"""Small common divisors, Section 8. Verify the tables and build their lifts."""
from collections import Counter
from itertools import product
import json
from pathlib import Path

from assembly import inject
from verify import EDGES, labels, turns, vector

BLOCKS = json.loads(Path(__file__).with_name("blocks.json").read_text())


def setup(name):
    data = BLOCKS["alternative"] if name == "443" else BLOCKS
    return data["sign"], [[labels(w) for w in row] for row in data["squares"]]


def table(name):
    for entry in BLOCKS["tables"][name]:
        w, marks = entry.split(".")
        yield labels(w), labels(marks)


def check_word(w, signs):
    for a, b, c in turns(w):
        assert 0 <= b < 12 and a//4 != b//4
        assert signs[b][a] != signs[b][c]


def verify_blocks():
    required = {f"{p}{q}{r}" for p, q, r in product(range(1, 10), repeat=3)
                if p+q+r in (9, 11) and (min(q, r) == 1 or p >= q >= r)}
    assert set(BLOCKS["tables"]) == required
    for name in sorted(required):
        target = labels(name)
        signs, squares = setup(name)
        assert len(signs) == 12 and len(squares) == 3
        assert all(len(row) == 12 and set(row) <= set("01") for row in signs)
        for i, row in enumerate(squares):
            assert len(row) == 4
            for w in row:
                assert len(w) == len(set(w)) == 4
                check_word(w, signs)
            assert [sum(col) for col in zip(*map(vector, row))] == [
                int(i not in (u//4, v//4)) for u, v in EDGES]
        vec = [0]*48
        visits = [Counter() for _ in range(3)]
        for word, marks in table(name):
            assert len(word) == sum(target)
            assert max(Counter(word).values()) <= (1 if len(word) == 9 else 2)
            check_word(word, signs)
            vec = [x+y for x, y in zip(vec, vector(word))]
            assert len(marks) == 3
            for i, j in enumerate(marks):
                assert set(word).intersection(squares[i][j])
                visits[i][j] += 1
        assert all(row == Counter({j: 4 for j in range(4)}) for row in visits)
        assert vec == [target[3-u//4-v//4] for u, v in EDGES]
    print(f"Verified {len(required)} uniform tables, including all square assignments.")


def reduce_profile(profile):
    p, extra = list(profile), [0]*3
    while sum(p) > 11:
        i = p.index(max(p))
        assert p[i] >= 5
        p[i] -= 4
        extra[i] += 1
    return p, extra


def profiles(sizes, length):
    """Run-length encoded profiles, with the part permutation for the one-row case."""
    a, b, c = sizes
    n, rem = divmod(a*b+a*c+b*c, length)
    assert 0 < a <= b <= c and not rem and n <= a*b
    if n == 1:
        p, extra = reduce_profile((b*c, a*c, a*b))
        order = sorted(range(3), key=lambda i: -p[i])
        yield [p[i] for i in order], [extra[i] for i in order], 1, order
        return
    d = length-3
    y, z = a*c-n, a*b-n
    total = 0
    for i, num in [(1, y), (2, z)]:
        whole, rem = divmod(num, d)
        for count, value in [(whole, d), (int(rem > 0), rem)]:
            if count:
                row = [1+d-value, 1, 1]
                row[i] += value
                yield (*reduce_profile(row), count, list(range(3)))
                total += count
    assert total <= n
    if total < n:
        yield (*reduce_profile((1+d, 1, 1)), n-total, list(range(3)))


def expand(p, extra, m):
    name = "".join(map(str, p))
    signs, squares = setup(name)
    for word, marks in table(name):
        for i, num in enumerate(extra):
            if not num:
                continue
            sq = squares[i][marks[i]]
            j = next(j for j, v in enumerate(word) if v in sq)
            t = word[j]
            h = sq.index(t)
            step = 1 if signs[t][word[j-1]] != signs[t][sq[(h+1) % 4]] else -1
            lap = tuple(sq[(h+step*l) % 4] for l in range(1, 5))
            word = word[:j+1] + lap*num + word[j+1:]
        check_word(word, signs)
        lift = inject(word, m)
        for a, b in product(range(m), repeat=2):
            shifts = a, b, a+b
            yield tuple((t, (j+shifts[t//4]) % m) for t, j in lift)


def assemble_blocks(k, m, sizes):
    """Return labels, words and link signs. Labels are in the original part order."""
    assert k >= 4 and m >= (k-1)//2
    g = 4*m
    assert all(v > 0 and v % g == 0 for v in sizes)
    small = tuple(v//g for v in sizes)
    weight = {(v, j): small[v//4] for v in range(12) for j in range(m)}
    counts = Counter()
    signs = None
    for p, extra, num, order in profiles(small, 2*k+1):
        lookup = [4*order[t//4]+t%4 for t in range(12)]
        s, _ = setup("".join(map(str, p)))
        current = {(lookup[t], lookup[u]): s[t][u] for t, u in product(range(12), repeat=2)}
        assert signs is None or signs == current
        signs = current
        for word in expand(p, extra, m):
            counts[tuple((lookup[v], j) for v, j in word)] += num
    return weight, counts, signs


if __name__ == "__main__":
    verify_blocks()
