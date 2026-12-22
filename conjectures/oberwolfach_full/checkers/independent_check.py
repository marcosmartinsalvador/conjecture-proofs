"""Reviewer's test of the average-44 and minimum-23 construction. Shares no code with the author's checker.

    python3 -I independent_check.py <path to conjectures/oberwolfach_full> [seconds]

The definition is the one of the source (Traetta, arXiv:2306.12713, page 1): the nights are
2-factors with the prescribed cycle lengths, and their edges partition K_n (n odd) or K_n
minus a perfect matching (n even). Edges are stored as a bit per unordered pair.
`lean_op` is a second test: a line-by-line Python copy of the definitions in Statement.lean.
`mirror` checks that the two tests agree, on correct plans and on damaged ones.
"""
import multiprocessing as mp
import os
import random
import sys
import time

HERE = os.path.abspath(sys.argv[1])
sys.path[:0] = [HERE, os.path.join(os.path.dirname(HERE), 'oberwolfach_three')]
from construct import schedule  # noqa: E402  (the program under test)


def bad(sizes, nights):
    """None if the nights solve OP(sizes); otherwise the reason they do not."""
    n = sum(sizes)
    nights = [list(map(list, t)) for t in nights]
    if len(nights) != (n - 1) // 2:
        return 'number of nights'
    seen = bytearray(n * n)
    for t in nights:
        if sorted(map(len, t)) != sorted(sizes):
            return 'table sizes'
        if sorted(x for c in t for x in c) != list(range(n)):
            return 'a diner missing or seated twice'
        for c in t:
            for x, y in zip(c, c[1:] + c[:1]):
                k = min(x, y) * n + max(x, y)
                if x == y or seen[k]:
                    return 'a pair repeated'
                seen[k] = 1
    left = [(x, y) for x in range(n) for y in range(x + 1, n) if not seen[x * n + y]]
    if n % 2:
        return 'a pair missing' if left else None
    ends = sorted(v for e in left for v in e)
    return None if ends == list(range(n)) else 'the pairs left out are not a perfect matching'


def cut(rng, total, parts, low):
    """total as a sum of `parts` integers, each at least low."""
    free = total - low * parts
    marks = sorted(rng.randint(0, free) for _ in range(parts - 1))
    return [low + b - a for a, b in zip([0] + marks, marks + [free])]


def case(rng):
    kind = rng.randrange(7)
    t = rng.randint(2, 11)
    if kind == 0:                       # average exactly 44, anything goes
        return kind, cut(rng, 44 * t, t, 3)
    if kind == 1:                       # average just above 44, so every order occurs
        return kind, cut(rng, 44 * t + rng.randint(1, 16), t, 3)
    if kind == 2:                       # as many short tables as the average allows
        s = rng.randint(1, 8)
        k = rng.randint(1, 3)
        short = [rng.randint(3, 31) for _ in range(s)]
        rest = max(44 * (s + k) + rng.randint(0, 15) - sum(short), 32 * k)
        return kind, short + cut(rng, rest, k, 32)
    if kind == 3:                       # one size repeated, one host
        s = rng.randint(1, 9)
        a = rng.randint(3, 31)
        return kind, [a] * s + [44 * (s + 1) + rng.randint(0, 15) - a * s]
    if kind == 4:                       # every table between 23 and 31, any number of them
        return kind, [rng.randint(23, 31) for _ in range(rng.randint(1, 40))]
    if kind == 5:                       # every table at least 23, small and large mixed
        return kind, [rng.randint(23, rng.choice([24, 28, 40, 90])) for _ in range(rng.randint(1, 20))]
    s = rng.randint(1, 40)              # only two sizes, both at least 23, many times
    a, b = rng.randint(23, 50), rng.randint(23, 50)
    return kind, [a] * s + [b] * rng.randint(0, 12)


def work(a):
    seed, stop = a
    rng = random.Random(seed)
    done, orders, most, wrong = [0] * 7, set(), 0, []
    while time.time() < stop:
        kind, sizes = case(rng)
        rng.shuffle(sizes)
        why = bad(sizes, schedule(list(sizes)))
        if why:
            wrong.append((sizes, why))
        done[kind] += 1
        orders.add(sum(sizes))
        most = max(most, len(sizes))
    return done, orders, most, wrong


# ---------- a literal copy of Statement.lean ----------
def path(x, z, ys):
    if not ys:
        return [(x, z), (z, x)]
    return [(x, ys[0]), (ys[0], x)] + path(ys[0], z, ys[1:])


def sides(night):
    return [e for t in night if t for e in path(t[0], t[0], t[1:])]


def lean_op(sizes, days, p):
    n = sum(sizes)
    pairs = [e for t in days for e in sides(t)]
    held = set(pairs)
    return (len(days) == (n - 1) // 2
            and all([len(c) for c in t] == list(sizes)
                    and sorted(x for c in t for x in c) == list(range(n)) for t in days)
            and all(p[x] < n and p[p[x]] == x and (p[x] == x) == (n % 2 == 1) for x in range(n))
            and len(pairs) == len(held)
            and all(((x, y) in held) == (y != x and y != p[x]) for x in range(n) for y in range(n)))


def in_order(sizes, night):
    """The same night with its tables listed in the order of `sizes`."""
    rest, out = [list(c) for c in night], []
    for d in sizes:
        k = next(i for i, c in enumerate(rest) if len(c) == d)
        out.append(rest.pop(k))
    return out


def partner(n, days):
    """The only map Statement.lean can use: whom x never meets (x itself if there is nobody)."""
    met = [{x} for x in range(n)]
    for t in days:
        for x, y in sides(t):
            met[x].add(y)
    return [min(set(range(n)) - met[x], default=x) for x in range(n)]


def mirror():
    rng, good, hurt = random.Random(23), 0, 0
    while good < 150:
        sizes = case(rng)[1]
        n = sum(sizes)
        if n > 400:
            continue
        days = [in_order(sizes, t) for t in schedule(list(sizes))]
        p = partner(n, days)
        assert bad(sizes, days) is None and lean_op(sizes, days, p), sizes
        good += 1
        swap = [[c[:] for c in t] for t in days]
        x, y = rng.sample(range(n), 2)
        k = rng.randrange(len(swap))
        swap[k] = [[y if v == x else x if v == y else v for v in c] for c in swap[k]]
        twice = [[c[:] for c in t] for t in days]
        twice[0][0][0] = twice[0][0][1]
        for other in (swap, twice, days[1:], days + days[:1], days[1:2] + days[1:]):
            q = partner(n, other)
            assert (bad(sizes, other) is None) == lean_op(sizes, other, q), sizes
            hurt += 1
        q = list(range(n)) if n % 2 == 0 else [(v + 1) % n for v in range(n)]
        assert not lean_op(sizes, days, q)
        hurt += 1
    print(f'{good} correct plans accepted by both tests; {hurt} damaged ones judged the same by both')


def damaged():
    """The checker must refuse wrong schedules."""
    sizes = [3, 4, 5, 228]
    good = [list(map(list, t)) for t in schedule(sizes)]
    assert bad(sizes, good) is None
    assert bad([3, 4, 6, 227], good) and bad(sizes, good[:-1])
    a = [[c[:] for c in t] for t in good]
    a[0][0][0], a[0][1][0] = a[0][1][0], a[0][0][0]
    assert bad(sizes, a)
    a = [[c[:] for c in t] for t in good]
    a[5] = [c[:] for c in a[6]]
    assert bad(sizes, a)


if __name__ == '__main__':
    damaged()
    mirror()
    seconds = float(sys.argv[2]) if len(sys.argv) > 2 else 45
    jobs = [(s, time.time() + seconds) for s in range(mp.cpu_count())]
    with mp.Pool() as pool:
        out = pool.map(work, jobs)
    print('schedules checked, by kind of list:', [sum(o[0][i] for o in out) for i in range(7)])
    orders = set().union(*(o[1] for o in out))
    print(f'orders {min(orders)} to {max(orders)}, {len(orders)} different, '
          f'residues modulo 16: {len({n % 16 for n in orders})}, most tables {max(o[2] for o in out)}')
    print('wrong:', sum((o[3] for o in out), []))
