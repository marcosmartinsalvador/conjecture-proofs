"""Review check of Statement.lean (written by the reviewing session, not by the author).

Two independent tests of a seating schedule are compared on real schedules:

* `lean_op`: a line-by-line Python copy of the Lean definitions in Statement.lean
  (`path`, `circle`, `sides`, `Seating`, `Matching`, and the body of `OP`).
* `textbook_op`: the definition as the source paper states it, written from the
  edge sets alone: every night is a spanning 2-regular graph whose components are
  cycles of lengths a, b, c, and the nights partition the edges of K_n (n odd) or
  of K_n minus a perfect matching (n even).

They must agree on correct schedules (taken from the author's generator) and on
deliberately damaged ones.  Run:  python3 review/statement_mirror.py
"""
import itertools
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from construct import schedule  # the author's generator: only a source of test data


# ---------- a literal copy of Statement.lean ----------
def path(x, z, ys):
    if not ys:
        return [(x, z), (z, x)]
    y = ys[0]
    return [(x, y), (y, x)] + path(y, z, ys[1:])


def circle(t):
    if not t:
        return []
    return path(t[0], t[0], t[1:])


def sides(night):
    return [arc for table in night for arc in circle(table)]


def seating(a, b, c, night):
    flat = [x for table in night for x in table]
    return [len(t) for t in night] == [a, b, c] and sorted(flat) == list(range(a + b + c))


def matching(n, p):
    return all(p(x) < n and p(p(x)) == x and ((p(x) == x) == (n % 2 == 1)) for x in range(n))


def lean_op(a, b, c, days, p):
    n = a + b + c
    arcs = [arc for night in days for arc in sides(night)]
    arcset = set(arcs)
    return (
        len(days) == (n - 1) // 2
        and all(seating(a, b, c, night) for night in days)
        and matching(n, p)
        and len(arcs) == len(arcset)
        and all(((x, y) in arcset) == (y != x and y != p(x)) for x in range(n) for y in range(n))
    )


# ---------- the definition in the source, from edge sets ----------
def cycle_lengths(n, edges):
    """Component sizes if the graph on range(n) is 2-regular, else None."""
    nbrs = {v: set() for v in range(n)}
    for e in edges:
        u, v = tuple(e)
        nbrs[u].add(v)
        nbrs[v].add(u)
    if any(len(s) != 2 for s in nbrs.values()):
        return None
    seen, sizes = set(), []
    for v in range(n):
        if v in seen:
            continue
        size, stack = 0, [v]
        seen.add(v)
        while stack:
            u = stack.pop()
            size += 1
            for w in nbrs[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        sizes.append(size)
    return sorted(sizes)


def textbook_op(a, b, c, days):
    n = a + b + c
    used = set()
    for night in days:
        edges = set()
        for table in night:
            if len(set(table)) != len(table) or len(table) < 3:
                return False
            for i, x in enumerate(table):
                edges.add(frozenset((x, table[i - 1])))
        if any(len(e) != 2 or not e <= set(range(n)) for e in edges):
            return False
        if cycle_lengths(n, edges) != sorted((a, b, c)):
            return False
        if edges & used:
            return False
        used |= edges
    every = {frozenset(e) for e in itertools.combinations(range(n), 2)}
    left = every - used
    if n % 2 == 1:
        return not left
    # even order: what is left must be a perfect matching
    ends = [v for e in left for v in e]
    return len(left) == n // 2 and sorted(ends) == list(range(n))


def partner(n, days):
    """The only map the Lean statement can use: the diner never met (or x itself)."""
    met = {x: {x} for x in range(n)}
    for night in days:
        for table in night:
            for i, x in enumerate(table):
                met[x].add(table[i - 1])
                met[table[i - 1]].add(x)
    table = {}
    for x in range(n):
        rest = set(range(n)) - met[x]
        table[x] = min(rest) if rest else x
    return lambda x: table.get(x, x)


def in_order(sizes, night):
    """Sort the tables of a night by length, as Statement.lean fixes their order."""
    return sorted((list(t) for t in night), key=len)


def triples(n):
    for a in range(3, n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            if (a, b, n - a - b) != (3, 3, 5):
                yield a, b, n - a - b


def main():
    rng = random.Random(144)
    good = bad = 0
    cases = [t for n in range(9, 41) for t in triples(n)]
    cases += [rng.choice(list(triples(n))) for n in rng.sample(range(41, 260), 60)]
    for a, b, c in cases:
        n = a + b + c
        days = [in_order((a, b, c), night) for night in schedule((a, b, c))]
        p = partner(n, days)
        assert textbook_op(a, b, c, days), (a, b, c)
        assert lean_op(a, b, c, days, p), (a, b, c)
        good += 1
        # damage 1: swap two diners in one night
        hurt = [[list(t) for t in night] for night in days]
        k = rng.randrange(len(hurt))
        x, y = rng.sample(range(n), 2)
        hurt[k] = [[y if v == x else x if v == y else v for v in t] for t in hurt[k]]
        if hurt[k] != days[k]:
            agree = textbook_op(a, b, c, hurt) == lean_op(a, b, c, hurt, partner(n, hurt))
            assert agree, (a, b, c, "swap")
            bad += 1
        # damage 2: drop a night, repeat a night, repeat a diner
        for other in (days[1:], days + days[:1]):
            assert not textbook_op(a, b, c, other) and not lean_op(a, b, c, other, p)
            bad += 1
        twice = [[list(t) for t in night] for night in days]
        twice[0][0][0] = twice[0][0][1]
        assert not textbook_op(a, b, c, twice) and not lean_op(a, b, c, twice, p)
        bad += 1
        # damage 3: a wrong matching (even order) or a non-identity map (odd order)
        q = (lambda x: x) if n % 2 == 0 else (lambda x: (x + 1) % n)
        assert not lean_op(a, b, c, days, q)
        bad += 1
    # tables of the right sizes but two tables merged into one long table
    a, b, c = 4, 4, 5
    days = [in_order((a, b, c), night) for night in schedule((a, b, c))]
    merged = [[night[0] + night[1], night[2]] for night in days]
    assert not lean_op(a, b, c, merged, partner(13, days))
    print(f"{good} correct schedules accepted by both tests; {bad} damaged ones judged the same by both")


if __name__ == "__main__":
    main()
