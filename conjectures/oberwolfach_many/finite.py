"""Decode explicit four-table schedules and check them against the pair condition."""
import sys
from base64 import b64decode
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(1, str(HERE.parent / "oberwolfach_three"))
from check import check
from rotate import develop, edges_of


def partitions(n):
    for a in range(3, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                yield a, b, c, n - a - b - c


@lru_cache(None)
def starters():
    result = {}
    with (HERE / "starters.txt").open() as f:
        for line in f:
            *header, encoded = line.split()
            n, period, a, b, c, d = map(int, header)
            v = b64decode(encoded, validate=True)
            assert len(v) == a+b+c+d or (period and len(v) % n == 0)
            sizes = tuple(sorted((a + (period == 0 and n % 4 == 1), b, c, d)))
            assert sum(sizes) == n
            assert sizes not in result
            result[sizes] = period, a, b, c, v
    return result


def finite(sizes):
    period, a, b, c, v = starters()[sizes]
    n = sum(sizes)

    def cut(t):
        return [t[:a], t[a:a+b], t[a+b:a+b+c], t[a+b+c:]]

    if period == 0:
        yield from develop(n, edges_of(cut(v)))
    else:
        for j in range(0, len(v), n):
            for i in range(period):
                yield cut([period * (x // period) + (x + i) % period
                           if x < n - 1 else x for x in v[j:j+n]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for n in range(13, 77):
        for sizes in partitions(n):
            assert sizes in starters(), sizes
    for sizes in starters():
        check(sizes, finite(sizes))
    print(len(starters()), "explicit schedules checked")
