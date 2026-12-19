"""Second review, own code: the arithmetic of Section 6 of PROOF.md by brute force.

A profile is a list of group sizes r_1 >= ... >= r_m >= 1 with sum n,
m >= 2, R = r_1.  For a given d it must satisfy

  (2)  m R - n <= 2 d
  (4)  n <= 3 t + R (1 + 2 floor(d/t) + 2 floor((d + T(t))/t))  for all 1 <= t <= R,

where T(t) is the total size of the groups smaller than t.  Section 6
(checked in Lean) says no profile exists when n >= 7 and n > 16 d.

Here: every partition of n is tried, with no pruning, for 7 <= n <= NMAX,
and for each n the least d that some profile survives is printed.
Both conditions get easier as d grows, so the least d decides all d.
At the end: a family of sizes that satisfies both with d = n/10.

Run with assertions on:  python3 profile_check.py [NMAX]
"""
import sys


def partitions(total, cap):
    if total == 0:
        yield ()
        return
    for first in range(min(total, cap), 0, -1):
        for rest in partitions(total - first, first):
            yield (first, *rest)


def survives(r, n, d):
    R, m = r[0], len(r)
    if m * R - n > 2 * d:
        return False
    for t in range(1, R + 1):
        T = sum(x for x in r if x < t)
        if n > 3 * t + R * (1 + 2 * (d // t) + 2 * ((d + T) // t)):
            return False
    return True


def least_d(n):
    best, witness = None, None
    for r in partitions(n, n):
        if len(r) < 2:
            continue
        hi = n if best is None else best - 1
        # smallest d in [0, hi] for which r survives (monotone in d)
        lo = 0
        if hi < 0 or not survives(r, n, hi):
            continue
        while lo < hi:
            mid = (lo + hi) // 2
            if survives(r, n, mid):
                hi = mid
            else:
                lo = mid + 1
        best, witness = lo, r
    return best, witness


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 48
    worst = None
    for n in range(7, nmax + 1):
        d, r = least_d(n)
        assert d is not None and n <= 16 * d, (n, d, r)
        ratio = n / d
        if worst is None or ratio > worst[0]:
            worst = (ratio, n, d, r)
        print(f"n={n:3d}  least d={d:2d}  n/d={ratio:5.2f}  e.g. {r}")
    print("largest n/d seen:", worst)
    print("no profile with n > 16 d for 7 <= n <=", nmax)
    # A family the two inequalities allow with d = n/10 (found from the table above):
    # four groups of 2s and two groups of s, n = 10s, d = s.  It fails with d = s - 1.
    assert all(survives((2*s,) * 4 + (s, s), 10 * s, s) for s in range(1, 400))
    assert all(not survives((2*s,) * 4 + (s, s), 10 * s, s - 1) for s in range(1, 400))
    # The example at the end of PROOF.md: six groups of R, d = R, n = 6R.
    assert all(survives((R,) * 6, 6 * R, R) for R in range(2, 200))
    print("sizes (2s,2s,2s,2s,s,s) with d = s = n/10 satisfy (2) and (4) for s = 1..399")
