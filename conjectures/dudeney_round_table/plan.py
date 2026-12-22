#!/usr/bin/env python3
"""Seat n people at a round table on (n-1)(n-2)/2 days so that everybody sits between every two others exactly once.

    python3 plan.py 13            print the plan for 13 people, one day per line, and check it
    python3 plan.py 3 120         make and check the plans for 3 to 120 people, without printing them
    python3 plan.py 13 --starts   print only the starting days; the others come from them by x -> x + 1

It follows PROOF.md: a circular order of 1..r, the colours it gives, for odd n one exchange of two colours, then
rounds and their translates. The orders and the lists for small n are read from the Lean files in this folder. The
check at the end knows nothing of the method: it counts every (person, two neighbours).
"""
import itertools, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def read(name):
    with open(os.path.join(HERE, name), encoding='utf-8') as f:
        return f.read()


def value(text, t):
    """the number written as 'a*t + b', 'a*t' or 'b'"""
    m = re.fullmatch(r'(?:(\d+)\*t)?(?: ?\+ ?)?(\d+)?', text.strip())
    return int(m[1] or 0) * t + int(m[2] or 0)


def recipes(prefix, count):
    """[(a, b, the order as text)] for h = a*t + b, from the first lines of the Lean files"""
    out = []
    for i in range(1, count + 1):
        m = re.search(r'`h = (\d+)\*t \+ (\d+)`.*?: (.*)\.\n', read(f'{prefix}{i:02d}.lean'))
        out.append((int(m[1]), int(m[2]), m[3]))
    return out


def blocks(text, t):
    u = []
    for run, single in re.findall(r'\[(.*?)\]|(\d+\*t \+ \d+|\d+)', text):
        if single:
            u.append(value(single, t))
            continue
        ends, _, step = run.partition(', step ')
        a, b = (value(x, t) for x in ends.split(' .. '))
        s = int(step or 1)
        u += range(a, b + 1, s) if a <= b else range(a, b - 1, -s)
    return u


def orders(r):
    """circular orders of 1..r to try, each as {number: place}"""
    h = r // 2
    if r % 2 == 1:
        us = [[int(x) for x in m[1].split(',')][:h] for m in
              re.finditer(r'fn \[([\d,\s]+)\]\)\n', read('OddSmall.lean').partition(f'theorem small{h} ')[2][:400])][:1]
        us += [blocks(x, (h - b) // a) for a, b, x in recipes('Odd', 13) if h >= b and (h - b) % a == 0]
        us.append(list(range(1, h + 1)))
        for u in us:
            assert sorted(u) == list(range(1, h + 1))
            p = {2 * j + 1: 2 * u[j] - 1 for j in range(h)} | {2 * j + 2: 2 * u[j] for j in range(h)}
            yield p | {r: 0}
    elif h % 2 == 1:
        us = [list(range(h))] + [blocks(x, (h - b) // a) for a, b, x in recipes('Two', 2) if h >= b and (h - b) % a == 0]
        for u in us:
            assert sorted(u) == list(range(h))
            yield {2 * j + 1: 2 * u[j] for j in range(h)} | {2 * j + 2: 2 * u[j] + 1 for j in range(h)}
    else:
        if r % 8 == 4:
            seq = [1, 2] + [x for y in range(3, r - 2, 4) for x in (y, y + 3, y + 2, y + 1)] + [r - 1, r]
        else:
            seq, y = [], 1
            while y < r - 1:
                long = y == r // 2 - 3
                seq += [y, y + 3, y + 2, y + 5, y + 4, y + 1] if long else [y, y + 3, y + 2, y + 1]
                y += 6 if long else 4
            seq += [r - 1, r]
        assert sorted(seq) == list(range(1, r + 1))
        yield {x: i for i, x in enumerate(seq)}


def colourings(r, place):
    """the splittings of U into r perfect matchings that belong to a circular order (Proposition 2); None is infinity"""
    m = 2 * r + 1
    at = {q: x for x, q in place.items()}
    # sign[x][y]: the sign at x of the type 0 edge between x and y (y = x stands for 0 and infinity)
    options = {}
    for x in place:
        ways = []
        for zero_first in (True, False):          # is the edge from x to 0 of type 0 (colour 2p) or type 1 (2p - 1)?
            zero, inf = (1 if x % 2 else -1), -1   # signs at x of its edges to 0 and to infinity
            last = zero if zero_first else inf
            sign = {}
            for k in range(1, r):
                y = at[(place[x] + k) % r]
                if y < x:
                    s = 1 if (x - y) % 2 else -1
                    if s == last:
                        break
                    sign[y] = last = s
                else:
                    sign[y] = last                 # its type 1 edge has the other sign at x, as it must
            else:
                if last != (inf if zero_first else zero):
                    ways.append((zero_first, sign))
        options[x] = ways
    xs = sorted(place)
    if r % 2:                                      # 0 gets the colours 2p
        choices = [[w for w in options[x] if w[0]] for x in xs]
        picks = itertools.product(*choices)
    else:                                          # of two opposite places one gives 0 the colour 2p, the other 2p - 1
        pairs = [(at[q], at[q + r // 2]) for q in range(r // 2)]
        two = [[(a, b) for a in options[x] for b in options[y] if a[0] != b[0]] for x, y in pairs]
        picks = ([w for _, w in sorted(itertools.chain(*(zip(p, w) for p, w in zip(pairs, pick))), key=lambda c: c[0])]
                 for pick in itertools.product(*two))
    for pick in picks:
        way = dict(zip(xs, pick))
        colour = [dict() for _ in range(r)]

        def put(c, a, b):
            assert a not in colour[c % r] and b not in colour[c % r]
            colour[c % r][a] = b
            colour[c % r][b] = a
        for x, y in itertools.combinations(xs, 2):
            t = 1 if (y - x) % 2 else -1
            for s in (1, -1):
                put(place[x] + place[y] - (way[x][1][y] != s), s * x % m, t * y % m)
        for x in xs:
            put(2 * place[x] - (not way[x][0]), (x if x % 2 else -x) % m, 0)
            put(2 * place[x] - way[x][0], -x % m, None)
        yield colour


def round_of(colour, m):
    """the cycle made of a colour and F = {x, -x}, {0, infinity}, if it passes through every point; else None"""
    way, x = [], 0
    while True:
        y = colour[x]
        way += [x, y]
        x = None if y == 0 else 0 if y is None else -y % m
        if x == 0:
            return way if len(way) == m + 1 else None


def repair(colours, m):
    """make every colour contain a pair with sum 1 (or {infinity, r + 1}) by one exchange (Proposition 3)"""
    r = len(colours)
    chain = {frozenset((x, (1 - x) % m)) for x in range(m) if (1 - x) % m != x} | {frozenset((None, r + 1))}
    pairs = [[e for e in chain if colours[c][next(iter(e))] in e] for c in range(r)]
    empty = [c for c in range(r) if not pairs[c]]
    if not empty:
        return colours
    if len(empty) > 1:
        return None
    q = empty[0]
    for p in range(r):
        if len(pairs[p]) < 2:
            continue
        cycles, seen = [], set()
        for v in colours[p]:
            if v in seen:
                continue
            cyc = []
            while v not in seen:
                w = colours[p][v]
                seen |= {v, w}
                cyc += [v, w]
                v = colours[q][w]
            cycles.append(cyc)
        for k in range(1, len(cycles)):
            for some in itertools.combinations(cycles, k):
                w = set(itertools.chain(*some))
                inside = sum(1 for e in pairs[p] if e <= w)
                if 0 < inside < len(pairs[p]):
                    a = {v: colours[q if v in w else p][v] for v in colours[p]}
                    b = {v: colours[p if v in w else q][v] for v in colours[p]}
                    if round_of(a, m) and round_of(b, m):
                        return [a if c == p else b if c == q else colours[c] for c in range(r)]
    return None


def from_lists(r):
    """the matchings of Small.lean"""
    text = read('Small.lean').partition(f'theorem good{r} ')[2].partition('⟨')[0]
    if not text:
        return None
    m = 2 * r + 1
    rows = [[int(x) for x in row.split(',')] for row in re.findall(r'\[([\d, ]+)\]', text)]
    name = lambda i: None if i == m else i
    return [{name(i): name(j) for i, j in enumerate(row)} for row in rows]


def starts(n):
    """the starting days for n people, as cycles on 0..m-1, None (infinity) and 'last'"""
    odd = n % 2
    r = (n - 2 - odd) // 2
    m = 2 * r + 1
    colours = from_lists(r)
    if colours is None:
        for place in orders(r):
            for found in colourings(r, place):
                colours = repair(found, m) if odd else found
                if colours:
                    break
            if colours:
                break
    if colours is None:
        raise SystemExit(f'no plan found for {n} people')
    rounds = [round_of(c, m) for c in colours]
    if not odd:
        return m, rounds
    # the last person sits inside one pair with sum 1 of every round, and inside the pair left over in F with the chain
    a = {x: (1 - x) % m for x in range(m)}
    a[(r + 1) % m], a[None] = None, (r + 1) % m
    left = {frozenset(e) for e in a.items()}
    out = []
    for c, way in zip(colours, rounds):
        i = next(i for i in range(0, m + 1, 2) if frozenset(way[i:i + 2]) in left and a[way[i]] == way[i + 1])
        left.remove(frozenset(way[i:i + 2]))
        out.append(way[:i + 1] + ['last'] + way[i + 1:])
    way = round_of(a, m)
    i = next(i for i in range(0, m + 1, 2) if frozenset(way[i:i + 2]) in left)
    out.append(way[:i + 1] + ['last'] + way[i + 1:])
    return m, out


def plan(n):
    if n in (6, 7, 9):                             # Raw.lean lists every day
        text = read('Raw.lean').partition(f'def t{n} ')[2].partition(': List')[0]
        return [[int(x) for x in row.split(',')] for row in re.findall(r'\[([\d, ]+)\]', text)]
    m, first = starts(n)
    name = lambda x, t: m if x is None else m + 1 if x == 'last' else (x + t) % m
    return [[name(x, t) for x in way] for way in first for t in range(m)]


def check(n, days):
    assert len(days) == (n - 1) * (n - 2) // 2
    seen = set()
    for day in days:
        assert sorted(day) == list(range(n))
        for i in range(n):
            x, y, z = day[i - 1], day[i], day[(i + 1) % n]
            seen.add((y, min(x, z), max(x, z)))
    assert len(seen) == n * (n - 1) * (n - 2) // 2


if __name__ == '__main__':
    numbers = [int(x) for x in sys.argv[1:] if x.isdigit()]
    if len(numbers) not in (1, 2) or min(numbers) < 3:
        raise SystemExit(__doc__)
    if len(numbers) == 2:
        for n in range(numbers[0], numbers[1] + 1):
            check(n, plan(n))
            print(f'{n} people, {(n - 1) * (n - 2) // 2} days: every person sat between every two others exactly once', flush=True)
    elif '--starts' in sys.argv and numbers[0] not in (6, 7, 9):
        m, first = starts(numbers[0])
        print(f'Add 0, 1, ..., {m - 1} (mod {m}) to the numbers of these {len(first)} days; {"A and B stay" if numbers[0] % 2 else "A stays"} the same:')
        for way in first:
            print(' '.join('A' if x is None else 'B' if x == 'last' else str(x) for x in way))
    else:
        days = plan(numbers[0])
        check(numbers[0], days)
        for day in days:
            print(' '.join(map(str, day)))
        print(f'{len(days)} days, checked: every person sat between every two others exactly once', file=sys.stderr)
