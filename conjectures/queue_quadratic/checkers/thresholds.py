#!/usr/bin/env python3
"""Numbers quoted on the page of the superpolynomial bound (review program).

The theorem: for every integer D >= 1 there is a finite bipartite graph of treewidth at
most 256*D^5 in which every queue layout has q queues with 2^D <= 4q.  So for a given
treewidth k the bound is

    new(k) = the largest ceil(2^D / 4) over the integers D >= 1 with 256*D^5 <= k,

and it says nothing for k < 256.  This program compares it, for every k, with

    published(k) = k + 1                             (Wiechert 2017),
    linear(k)    = k + ceil((k + 1)/16)              (the page queue_treewidth),
    power(k)     = ceil(k^2 / (120*ceil(log2 k)))    (the page queue_power, k >= 56),

and with k^2 and k^3.  All arithmetic is exact (integers).  new(k) is constant on each
step 256*D^5 <= k < 256*(D+1)^5 while the other bounds grow with k, so new(k) is larger
than f(k) on the whole step exactly when it is larger at the last k of the step.
"""
from math import ceil

def step_lo(D): return 256 * D**5
def step_hi(D): return 256 * (D + 1)**5 - 1          # last k of the step of D
def new(D): return -(-2**D // 4)                      # ceil(2^D / 4)

def clog2(k): return (k - 1).bit_length()
def published(k): return k + 1
def linear(k): return k + -(-(k + 1) // 16)
def power(k): return -(-(k * k) // (120 * clog2(k)))
def square(k): return k * k
def cube(k): return k**3

def first_D_from_which(f, limit=4000):
    """Smallest D0 such that new(D) > f(k) for every k of the step of D, for all D0 <= D <= limit."""
    good_from = None
    for D in range(1, limit + 1):
        if new(D) > f(step_hi(D)):
            if good_from is None:
                good_from = D
        else:
            good_from = None
    return good_from

def first_D_somewhere(f, limit=4000):
    """Smallest D with new(D) > f(k) at the first k of its step."""
    for D in range(1, limit + 1):
        if new(D) > f(step_lo(D)):
            return D

def main():
    print("D, first treewidth k = 256*D^5, queues needed (at least)")
    for D in (1, 2, 3, 4, 5, 8, 10, 16, 20, 32, 36, 40, 64, 66, 82, 100):
        print(f"  D = {D:3d}   k = {step_lo(D):>16,d}   queues >= {new(D):,d}")
    print()
    rows = [("the published k + 1", published), ("k + ceil((k+1)/16)", linear),
            ("k^2/(120 ceil(log2 k))", power), ("k^2", square), ("k^3", cube)]
    for name, f in rows:
        a = first_D_somewhere(f)
        b = first_D_from_which(f)
        print(f"larger than {name}:")
        print(f"  first at D = {a} (k = {step_lo(a):,d}: {new(a):,d} against {f(step_lo(a)):,d})")
        print(f"  for every k >= {step_lo(b):,d} (D = {b} and all larger D, checked up to D = 4000)")
    # the written proof's remark: more than k^2 for every k >= 256*82^5
    assert step_lo(82) == 949_093_998_592
    assert all(new(D) > square(step_hi(D)) for D in range(82, 4001))
    print()
    print("the written proof's remark holds: more than k^2 queues for every k >= 256*82^5 =",
          f"{step_lo(82):,d} (checked for D up to 4000;")
    print("  beyond that 2^D doubles at each step while (256*(D+1)^5)^2 grows by a factor below 2)")
    # which page gives the best bound where
    b = first_D_from_which(power)
    print()
    print("best of the three bounds of this repository:")
    print("  k from 32 to 1401: k + ceil((k+1)/16); equal to the k^2/log k bound at k = 1402")
    print(f"  k from 1403 to {step_lo(b) - 1:,d}: the k^2/log k bound, except on the steps listed next")
    exc = [D for D in range(1, b) if any(new(D) > power(k) for k in (step_lo(D),)) ]
    shown = 0
    for D in exc:
        # largest k of the step where new(D) > power(k): power is non-decreasing in k here
        lo, hi = step_lo(D), step_hi(D)
        if lo < 1403:
            continue
        a, c = lo, hi
        while a < c:
            m = (a + c + 1) // 2
            if new(D) > power(m): a = m
            else: c = m - 1
        print(f"    D = {D}: the new bound is larger for k from {lo:,d} to {a:,d}")
        shown += 1
    if not shown:
        print("    (there is no such step)")
    print(f"  k >= {step_lo(b):,d}: the new bound")

if __name__ == "__main__":
    main()
