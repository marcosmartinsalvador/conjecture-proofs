"""Regression and range checks. See PROOF.md for commands and ranges."""

import argparse
import sys
from time import monotonic

from construct import layers
from verify import verify


def boundary(limit, odd=False):
    # Direct BHM floor condition, independent of the block schedule.
    for m in range(3, limit+1):
        for k in range(1, (m+1)//2):
            n = 2*k*(m-2)//(m-2*k)
            if n >= m and (not odd or (m % 2 and n % 2)):
                yield m, n


def small(limit):
    for m in range(1, limit+1):
        for n in range(1, limit+1):
            if m+n >= 3:
                yield m, n


def sweep(cases, check):
    start = monotonic()
    graphs = drawings = edges = 0
    for m, n in cases:
        try:
            drawings += check(m, n, layers(m, n))
        except Exception:
            print("failed at", m, n, file=sys.stderr)
            raise
        graphs += 1
        edges += m*n
    print(graphs, "graphs,", drawings, "layers,", edges, "edges,",
          round(monotonic()-start, 1), "seconds")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("range", choices=["small", "exceptions", "boundary"])
    parser.add_argument("limit", type=int)
    parser.add_argument("--direct", action="store_true")
    args = parser.parse_args()
    check = verify
    if args.direct:
        from direct import check
    if args.range == "small":
        cases = small(args.limit)
    else:
        cases = boundary(args.limit, odd=args.range == "exceptions")
    sweep(cases, check)
