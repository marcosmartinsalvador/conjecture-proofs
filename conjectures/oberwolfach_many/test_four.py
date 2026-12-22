"""End-to-end tests. Only the resulting nights are given to the pair checker."""
import argparse
import sys
from random import Random

from finite import check, partitions
from four import schedule, select
from rotate import cycles, halves


def write_bases():
    """Feed the independent translation and pair test in replay.cpp."""
    for n in range(101, 151):
        for sizes in partitions(n):
            rule, _, counts = select(sizes)
            edges = rule.frame.edges(rule.script(counts))
            bases = halves(n, edges) if n % 4 == 1 else [cycles(n, edges)]
            for tables in bases:
                assert len(tables) == 4
                sys.stdout.buffer.write(bytes(map(len, tables)))
                sys.stdout.buffer.write(bytes(x for table in tables for x in table))


def test(lo, hi, random_cases):
    count = 0
    for n in range(lo, hi+1):
        for sizes in partitions(n):
            check(sizes, schedule(sizes))
            count += 1
    print(count, "schedules at orders", lo, "through", hi, flush=True)
    rng = Random(381)
    for sizes in [(78,80,81,82), (3,3,7,120), (9,9,9,130), (3,4,4,122)]:
        check(sizes, schedule(sizes))
    for j in range(random_cases):
        fixed = j % 4
        sizes = [rng.randint(3, 10) for _ in range(fixed)]
        sizes.extend(rng.randint(30, 275) for _ in range(4-fixed))
        rng.shuffle(sizes)
        check(sizes, schedule(sizes))
    print("4 regression cases and", random_cases, "random schedules")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lo", type=int, default=77)
    parser.add_argument("--hi", type=int, default=100)
    parser.add_argument("--random", type=int, default=100)
    parser.add_argument("--bases", action="store_true", help="write binary input for replay.cpp")
    args = parser.parse_args()
    if args.bases:
        write_bases()
    else:
        test(args.lo, args.hi, args.random)
