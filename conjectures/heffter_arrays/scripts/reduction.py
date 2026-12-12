#!/usr/bin/env python3
"""The remark of ../PROOF.md, section 9 (not part of the claim): from Theorem 1 and the
literature to integer Heffter arrays H(M, N; s, k).

    python3 reduction.py            default: M, N <= 150
    python3 reduction.py 200

  R1  every admissible (M, N, s, k) with M, N <= LIMIT is sent by the case analysis of
      section 9 to one of the cited results, whose hypotheses (as quoted in section 9) hold;
      none falls through.  The cited results themselves are not tested here.
  R2  every admissible (M, N, s, k) with M, N <= LIMIT that section 9 sends to Theorem 1
      (gcd(s, k) = 1, odd pair with smaller member 3 or 5, directly or after halving s) is
      built from construct.py and tested from scratch as an integer Heffter array.
"""
import math
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import construct  # noqa: E402


def admissible(limit):
    for M in range(3, limit + 1):
        for N in range(3, limit + 1):
            for s in range(3, N + 1):
                if (M * s) % N:
                    continue
                k = M * s // N
                if 3 <= k <= M and (N * k) % 4 in (0, 3):
                    yield M, N, s, k


def route(M, N, s, k):
    """Section 9, case by case.  Returns (name of the result used, data for Theorem 1 or None)."""
    d = math.gcd(s, k)
    if d > 1:
        if d % 4 == 0:
            return "MP22 Thm 1.4(1)", None
        if d % 4 == 1:
            assert d >= 5
            return ("MP22 Thm 1.4(2)" if (N * k) % 4 == 3 else "MP25 Thm A"), None
        if d % 4 == 2:
            assert (N * k) % 4 == 0          # s, k even, so Nk is even
            return "MP22 Thm 1.4(3)", None
        return "MP22 Thm 1.4(4)", None
    t = False
    if k % 2 == 0:                           # transpose the whole array: k odd from now on
        M, N, s, k, t = N, M, k, s, True
    c = M // k
    assert M == c * k and N == c * s
    if s % 4 == 0:
        return ("MP22 Thm 1.5" if k != 5 else "MP25 Lemmas 4.1-4.2"), None
    s_odd, cc, halved = (s, c, False) if s % 2 else (s // 2, 2 * c, True)
    assert s_odd % 2 == 1 and s_odd >= 3 and math.gcd(s_odd, k) == 1 and s_odd != k
    assert (s_odd * k * cc) % 4 in (0, 3)
    lo, hi = min(s_odd, k), max(s_odd, k)
    if lo >= 7:
        return "PT Thm 1.8" + (" (halved)" if halved else ""), None
    assert (lo == 3 and hi >= 5) or (lo == 5 and hi >= 7)
    return "Theorem 1" + (" (halved)" if halved else ""), (t, M, N, s, k, c, s_odd, cc, halved, lo, hi)


def ihs(a, b, c):
    """IHS(a, b; c) for an odd coprime pair with smaller member 3 or 5 (Theorem 1)."""
    if b < a:
        return construct.build(a, b, c)
    return [[list(col) for col in zip(*A)] for A in construct.build(b, a, c)]   # transpose


def build(info):
    t, M, N, s, k, c, s_odd, cc, halved, lo, hi = info
    blocks = ihs(s_odd, k, cc)                          # cc arrays of size s_odd x k
    if halved:                                         # stack consecutive pairs: s x k
        blocks = [blocks[2 * i] + blocks[2 * i + 1] for i in range(c)]
    H = [[0] * N for _ in range(M)]                    # 0 = empty cell
    for i, A in enumerate(blocks):                     # transposed blocks (k x s) on the diagonal
        for r in range(k):
            for q in range(s):
                H[i * k + r][i * s + q] = A[q][r]
    if t:
        H = [list(col) for col in zip(*H)]
    return H


def is_integer_heffter(H, M, N, s, k):
    """M x N, s filled cells per row, k per column, all line sums 0, absolute values 1..Nk once."""
    if len(H) != M or any(len(r) != N for r in H):
        return False
    if any(sum(1 for e in r if e) != s or sum(r) for r in H):
        return False
    cols = list(zip(*H))
    if any(sum(1 for e in col if e) != k or sum(col) for col in cols):
        return False
    return sorted(abs(e) for r in H for e in r if e) == list(range(1, N * k + 1))


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    print("$ python3 reduction.py %d" % limit)
    tally, built, failed, total = Counter(), 0, [], 0
    for M, N, s, k in admissible(limit):
        total += 1
        name, info = route(M, N, s, k)
        tally[name] += 1
        if info is not None:
            H = build(info)
            if is_integer_heffter(H, M, N, s, k):
                built += 1
            else:
                failed.append((M, N, s, k))
    print("R1  admissible (M, N, s, k) with M, N <= %d: %d, every one routed (none falls through)" % (limit, total))
    for name in sorted(tally):
        print("      %-24s %6d" % (name, tally[name]))
    print("R2  %s  arrays built from Theorem 1 and tested as integer Heffter arrays: %d, failures: %d"
          % ("PASS" if not failed else "FAIL", built, len(failed)))
    for f in failed[:10]:
        print("      FAIL", f)
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
