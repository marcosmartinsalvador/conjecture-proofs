#!/usr/bin/env python3
"""The numbers quoted on this page (review program, exact integers).

The claim: for every integer D >= 1 there is a finite graph of treewidth at most 32*D^3 in
which every queue layout has q queues with 2^D <= 4q.  So for a given treewidth k

    new(k) = the largest ceil(2^D / 4) over the integers D >= 1 with 32*D^3 <= k

(nothing for k < 32).  Compared, for every k, with

    published(k) = k + 1                             (Wiechert 2017),
    linear(k)    = k + ceil((k + 1)/16)              (queue_treewidth),
    power(k)     = ceil(k^2 / (120*ceil(log2 k)))    (queue_power, k >= 56),
    fifth(k)     = the bound of queue_quadratic: the same with 256*D^5,

and with k^2 and k^3.  new(k) is constant on a step 32*D^3 <= k < 32*(D+1)^3 while the other
bounds do not fall with k, so new(k) is larger on the whole step exactly when it is larger at
the last k of the step.
"""
LIMIT = 4000

def lo(D): return 32 * D**3
def hi(D): return 32 * (D + 1)**3 - 1
def new(D): return -(-2**D // 4)
def clog2(k): return (k - 1).bit_length()
def published(k): return k + 1
def linear(k): return k + -(-(k + 1) // 16)
def power(k): return -(-(k * k) // (120 * clog2(k)))
def fifth(k):
    D = 0
    while 256 * (D + 1)**5 <= k: D += 1
    return new(D) if D else 0

def always_from(f):
    start = None
    for D in range(1, LIMIT + 1):
        if new(D) > f(hi(D)):
            start = start or D
        else:
            start = None
    return start

def first(f):
    return next(D for D in range(1, LIMIT + 1) if new(D) > f(lo(D)))

def last_better(D, f):
    """largest k of the step of D where new(D) > f(k); None if there is none"""
    a, c = lo(D), hi(D)
    if new(D) <= f(a): return None
    while a < c:
        m = (a + c + 1) // 2
        if new(D) > f(m): a = m
        else: c = m - 1
    return a

rows = [("k + 1", published), ("k + ceil((k+1)/16)", linear),
        ("k^2/(120 ceil(log2 k))", power), ("k^2", lambda k: k*k), ("k^3", lambda k: k**3)]
for name, f in rows:
    a, b = first(f), always_from(f)
    print(f"larger than {name}: first at D = {a}, k = {lo(a):,d} ({new(a):,d} against {f(lo(a)):,d}); "
          f"for every k >= {lo(b):,d} (D = {b}; checked to D = {LIMIT})")
    for D in range(a, b):
        t = last_better(D, f)
        if t is not None:
            print(f"    in between: D = {D}, k from {lo(D):,d} to {t:,d}")
# never below the older superpolynomial bound: 256 D^5 >= 32 D^3 for every D >= 1
assert all(256 * D**5 >= 32 * D**3 for D in range(1, LIMIT + 1))
print("never below the bound of queue_quadratic: 32 D^3 <= 256 D^5 for every D >= 1")
for D in (21, 22, 30, 35, 40, 50, 64):
    print(f"  D = {D}: k = {lo(D):,d}, at least {new(D):,d} queues; queue_quadratic at the same k: {fifth(lo(D)):,d}")
