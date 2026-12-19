"""Where the theorem holds and where it says something new. No dependencies.

Run from the repository root:  python3 conjectures/queue_power/checkers/thresholds.py

The Lean statement `QueuePower.Bound` gives, for all k and m with
    m >= 2,  k >= 20,  4(2m + 2) <= k,  k <= 2^m,
a finite bipartite graph of treewidth at most k in which every layout with q queues has
k*k <= 120*m*q. So its queue-number is at least ceil(k^2 / (120 m)). This program finds

1. for which k some m satisfies the four conditions, and which m is best;
2. from which k on the bound is larger than the published lower bound k + 1, than the
   public unrefereed claim k + 2, and than k + ceil((k+1)/16) (the page queue_treewidth);
3. the arithmetic behind `QueuePower.Power`: (120 m)^2 <= 2^(m-1) for m >= 32.

Ranges are checked up to LIMIT; the comments say why nothing changes beyond it.
"""
LIMIT = 10**6


def clog2(k):
    """ceil(log2 k) for k >= 1."""
    return (k - 1).bit_length()


def ok(k, m):
    return m >= 2 and k >= 20 and 4 * (2 * m + 2) <= k and k <= 2**m


def bound(k):
    """ceil(k^2 / (120 ceil(log2 k)))."""
    m = clog2(k)
    return -(-k * k // (120 * m))


# 1. which k are covered
covered = [k for k in range(1, 2000) if any(ok(k, m) for m in range(2, 64))]
first = covered[0]
assert covered == list(range(first, 2000))
assert all(ok(k, clog2(k)) for k in range(first, LIMIT + 1))
# the smallest admissible m is ceil(log2 k), and it gives the largest bound
assert all(min(m for m in range(2, 64) if ok(k, m)) == clog2(k) for k in range(first, 5000))
print(f"1. some m satisfies the four conditions exactly for k >= {first} "
      f"(checked for k < 2000; m = ceil(log2 k) works for every k from {first} to {LIMIT})")
# beyond LIMIT: 8m + 8 <= k holds since m = ceil(log2 k) < k/8 - 1 for k >= 56.


# 2. where the bound says something new
def last_failure(f):
    """largest k in [first, LIMIT] where bound(k) > f(k) fails"""
    bad = [k for k in range(first, LIMIT + 1) if not bound(k) > f(k)]
    return bad[-1] if bad else None


for name, f in (("k + 1", lambda k: k + 1),
                ("k + 2", lambda k: k + 2),
                ("k + ceil((k+1)/16)", lambda k: k + -(-(k + 1) // 16))):
    b = last_failure(f)
    wins_before = [k for k in range(first, b + 1) if bound(k) > f(k)]
    print(f"2. bound(k) > {name} for every k from {b + 1} to {LIMIT}; "
          f"it fails at k = {b}; smaller k where it holds: {wins_before or 'none'}")
# beyond LIMIT: k^2/(120 ceil(log2 k)) > 2k as soon as k > 240 ceil(log2 k), true from 2881 on.
assert all(k > 240 * clog2(k) for k in range(2881, LIMIT + 1))

for k in (56, 100, 1000, 1320, 1321, 1403, 2048, 4096, 10**4, 10**5, 10**6, 2**32):
    print(f"   k = {k}: m = {clog2(k)}, bound = {bound(k)}, k + 1 = {k + 1}, "
          f"k + ceil((k+1)/16) = {k + -(-(k + 1) // 16)}")

# 3. the fixed power
assert all((120 * m) ** 2 <= 2 ** (m - 1) for m in range(32, 2000))
m0 = max(m for m in range(2, 2000) if not (120 * m) ** 2 <= 2 ** (m - 1)) + 1
print(f"3. (120 m)^2 <= 2^(m-1) for 32 <= m < 2000 (it holds from m = {m0} on, so the "
      "threshold 2^32 of the statement is not the least possible); "
      "for k >= 2^32, with m = ceil(log2 k): (120 m)^2 <= 2^(m-1) < k, "
      "and k^2 <= 120 m q gives k^3 <= q^2")
