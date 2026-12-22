"""Review check of Statement.lean and of the author's generator (written by the reviewing
session, not by the author), 22 December 2026.

Two independent tests of a seating schedule for four tables are compared:

* `lean_op`: a line-by-line Python copy of the Lean definitions in Statement.lean
  (`path`, `circle`, `sides`, `Seating`, `Matching`, and the body of `OP`).
* `textbook_op`: the definition of the source, from edge sets alone: every night is a
  spanning 2-regular graph whose components are cycles of the four given lengths, and the
  nights partition the edges of K_n (n odd) or of K_n minus a perfect matching (n even).

Part 1 (default): both tests agree on correct schedules (taken from the author's generator)
and on deliberately damaged ones.
Part 2 (--sweep): `textbook_op` alone on every quadruple in a range of orders, and on random
larger ones.  It shares no code with the author's `check.py`.

Run from anywhere:
    python3 review/statement_mirror.py [--sweep LO HI | --random COUNT MAXSIZE SEED]
"""
import argparse
import itertools
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from four import schedule  # the author's generator: only a source of test data


# ---------- a literal copy of Statement.lean ----------
def path(x, z, ys):
    if not ys:
        return [(x, z), (z, x)]
    y = ys[0]
    return [(x, y), (y, x)] + path(y, z, ys[1:])


def circle(t):
    return path(t[0], t[0], t[1:]) if t else []


def sides(night):
    return [arc for table in night for arc in circle(table)]


def seating(sizes, night):
    flat = [x for table in night for x in table]
    return [len(t) for t in night] == list(sizes) and sorted(flat) == list(range(sum(sizes)))


def matching(n, p):
    return all(p(x) < n and p(p(x)) == x and ((p(x) == x) == (n % 2 == 1)) for x in range(n))


def lean_op(sizes, days, p):
    n = sum(sizes)
    arcs = [arc for night in days for arc in sides(night)]
    arcset = set(arcs)
    return (len(days) == (n - 1) // 2
            and all(seating(sizes, night) for night in days)
            and matching(n, p)
            and len(arcs) == len(arcset)
            and all(((x, y) in arcset) == (y != x and y != p(x))
                    for x in range(n) for y in range(n)))


# ---------- the definition in the source, from edge sets ----------
def cycle_lengths(n, edges):
    """Sorted component sizes if the graph on range(n) is 2-regular, else None."""
    nbrs = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    if any(len(s) != 2 or s[0] == s[1] for s in nbrs):
        return None
    seen, out = [False] * n, []
    for v in range(n):
        if seen[v]:
            continue
        size, last, now = 0, None, v
        while not seen[now]:
            seen[now] = True
            size += 1
            a, b = nbrs[now]
            last, now = now, (a if a != last else b)
        out.append(size)
    return sorted(out)


def textbook_op(sizes, days):
    n = sum(sizes)
    used = set()
    for night in days:
        edges = set()
        for table in night:
            for i, x in enumerate(table):
                y = table[i - 1]
                if x == y or not (0 <= x < n and 0 <= y < n):
                    return False
                edges.add((x, y) if x < y else (y, x))
        if len(edges) != n or cycle_lengths(n, edges) != sorted(sizes):
            return False
        if not used.isdisjoint(edges):
            return False
        used |= edges
    missing = n * (n - 1) // 2 - len(used)
    if n % 2 == 1:
        return missing == 0
    if missing != n // 2:
        return False
    left = [(x, y) for x, y in itertools.combinations(range(n), 2) if (x, y) not in used]
    return sorted(v for e in left for v in e) == list(range(n))


def partner(n, days):
    """The only map the Lean statement can use: the diner never met (or x itself)."""
    met = {x: {x} for x in range(n)}
    for night in days:
        for table in night:
            for i, x in enumerate(table):
                met[x].add(table[i - 1])
                met[table[i - 1]].add(x)
    out = {}
    for x in range(n):
        rest = set(range(n)) - met[x]
        out[x] = min(rest) if rest else x
    return lambda x: out.get(x, x)


def in_order(night):
    return sorted((list(t) for t in night), key=len)


def quads(n):
    for a in range(3, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                if (a, b, c, n - a - b - c) != (3, 3, 3, 3):
                    yield a, b, c, n - a - b - c


def compare():
    rng = random.Random(145)
    good = bad = 0
    cases = [q for n in range(13, 29) for q in quads(n)]
    cases += [rng.choice(list(quads(n))) for n in rng.sample(range(29, 200), 60)]
    for sizes in cases:
        n = sum(sizes)
        days = [in_order(night) for night in schedule(sizes)]
        p = partner(n, days)
        assert textbook_op(sizes, days) and lean_op(sizes, days, p), sizes
        good += 1
        hurt = [[list(t) for t in night] for night in days]
        k = rng.randrange(len(hurt))
        x, y = rng.sample(range(n), 2)
        hurt[k] = [[y if v == x else x if v == y else v for v in t] for t in hurt[k]]
        assert textbook_op(sizes, hurt) == lean_op(sizes, hurt, partner(n, hurt)), sizes
        for other in (days[1:], days + days[:1]):
            assert not textbook_op(sizes, other) and not lean_op(sizes, other, p)
        twice = [[list(t) for t in night] for night in days]
        twice[0][0][0] = twice[0][0][1]
        assert not textbook_op(sizes, twice) and not lean_op(sizes, twice, p)
        q = (lambda x: x) if n % 2 == 0 else (lambda x: (x + 1) % n)
        assert not lean_op(sizes, days, q)
        merged = [[night[0] + night[1], night[2], night[3]] for night in days]
        assert not lean_op(sizes, merged, p) and not textbook_op(sizes, merged)
        bad += 6
    print(f"{good} correct schedules accepted by both tests;",
          f"{bad} damaged ones judged the same by both")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--sweep", type=int, nargs=2)
    ap.add_argument("--random", type=int, nargs=3)
    a = ap.parse_args()
    if a.sweep:
        count = 0
        for n in range(a.sweep[0], a.sweep[1] + 1):
            for sizes in quads(n):
                assert textbook_op(sizes, list(schedule(sizes))), sizes
                count += 1
        print(f"every quadruple except (3,3,3,3) with {a.sweep[0]} <= n <= {a.sweep[1]}:",
              count, "schedules, all correct")
    elif a.random:
        rng = random.Random(a.random[2])
        big = 0
        for _ in range(a.random[0]):
            small = rng.randint(0, 3)
            sizes = tuple(sorted([rng.randint(3, 12) for _ in range(small)]
                                 + [rng.randint(3, a.random[1]) for _ in range(4 - small)]))
            if sizes == (3, 3, 3, 3):
                continue
            assert textbook_op(sizes, list(schedule(sizes))), sizes
            big = max(big, sum(sizes))
        print(a.random[0], "random quadruples, largest order", big, "all correct")
    else:
        compare()
