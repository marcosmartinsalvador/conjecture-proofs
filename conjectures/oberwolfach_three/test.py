"""Exercise the schedule generator and check the actual pairs."""
import argparse
import random

from check import check
from construct import schedule


def triples(n):
    for a in range(3, n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            t = a, b, n - a - b
            if t != (3, 3, 5):
                yield t


def exhaustive(make, lo, hi):
    count = 0
    for n in range(lo, hi + 1):
        for t in triples(n):
            check(t, make(t))
            count += 1
    print(f"{count} triples passed for {lo} <= n <= {hi}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lo", type=int, default=9)
    parser.add_argument("--hi", type=int, default=150)
    parser.add_argument("--random", type=int, default=100)
    args = parser.parse_args()
    exhaustive(schedule, args.lo, args.hi)
    rng = random.Random(1967)
    for i in range(args.random):
        n = rng.randrange(151, 1201)
        if i % 4 == 0:
            a = rng.randrange(3, 20)
            b = rng.randrange(a, 20)
        elif i % 4 == 1:
            a = rng.randrange(3, 20)
            b = (n - a) // 2
        else:
            a, b = rng.sample(range(3, n - 5), 2)
            a, b = min(a, b), abs(a - b) + 2
        sizes = [a, b, n - a - b]
        rng.shuffle(sizes)
        check(sizes, schedule(sizes))
    print(f"{args.random} random cases passed")
