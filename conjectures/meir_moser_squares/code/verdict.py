#!/usr/bin/env python3
"""Check the three conditions on the account written by place.cpp, with exact integers.

All lengths in the account are integers in units of 2^-frac_bits and are upper
bounds (lower bounds for the reservoir's '_lo' ends), as written by place.cpp.

  1. for every l >= J:  sum_{l <= j < l+16} (j/48) W_j <= 0.87
  2. R <= 0.011 and S <= 0.006
  3. reservoir x0 <= y0:  x0 >= 0.4 sqrt(T),  y0 <= 2 sqrt(T),  x0*y0 <= 0.55 T,  T = 2^-logM

Usage: python3 verdict.py account.txt
"""
import sys
from fractions import Fraction


def read_account(path):
    acc = {"bins": {}}
    with open(path) as fh:
        lines = [ln.split() for ln in fh if ln.strip() and not ln.startswith("#")]
    i = 0
    while i < len(lines):
        f = lines[i]
        key = f[0]
        if key in ("logM", "J", "frac_bits", "jmax"):
            acc[key] = int(f[1])
        elif key in ("R", "S"):
            acc[key] = int(f[1])
        elif key == "reservoir":
            acc["res"] = tuple(int(x) for x in f[1:5])
        elif key == "check_M_times_free_area":
            acc["check"] = f[1]
        elif key == "counts":
            acc["counts"] = " ".join(f[1:])
        elif key == "bins":
            nb = int(f[1])
            for k in range(nb):
                j, w = lines[i + 1 + k]
                j, w = int(j), int(w)
                assert j not in acc["bins"], "bin listed twice"
                acc["bins"][j] = w
            i += nb
        else:
            raise ValueError(f"unknown line {f}")
        i += 1
    return acc


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "account.txt"
    a = read_account(path)
    logM, J, fb, jmax = a["logM"], a["J"], a["frac_bits"], a["jmax"]
    U = 1 << fb                       # one unit of length is 1/U
    TU2 = 1 << (2 * fb - logM)        # T in units of 1/U^2
    ok = True

    # jmax: the last bin with b(j) > 60.4 T / J, i.e. 10 J^4 > 604 j^3
    assert 10 * J ** 4 > 604 * jmax ** 3 and 10 * J ** 4 <= 604 * (jmax + 1) ** 3
    bins = a["bins"]
    assert all(J <= j <= jmax and w >= 0 for j, w in bins.items()), "bin out of range"

    # Condition 1, exactly: 100 * sum_j j W_j <= 87 * 48 * U for every window of 16 bins.
    lim = 87 * 48 * U
    worst, worst_l = 0, J
    win = 0
    for j in range(J, jmax + 16):
        win += j * bins.get(j, 0)
        if j - 16 >= J:
            win -= (j - 16) * bins.get(j - 16, 0)
        l = max(J, j - 15)
        if win > worst:
            worst, worst_l = win, l
    c1 = 100 * worst <= lim
    load = Fraction(worst, 48 * U)
    print(f"condition 1: max over l >= {J} of sum (j/48) W_j = {float(load):.6f} (at l = {worst_l}),"
          f" limit 0.87: {'holds' if c1 else 'FAILS'}")
    ok &= c1

    # Condition 2
    R, S = a["R"], a["S"]
    c2r = 1000 * R <= 11 * U
    c2s = 1000 * S <= 6 * U
    print(f"condition 2: R <= {float(Fraction(R, U)):.6f} (limit 0.011): {'holds' if c2r else 'FAILS'};"
          f" S <= {float(Fraction(S, U)):.6f} (limit 0.006): {'holds' if c2s else 'FAILS'}")
    ok &= c2r and c2s

    # Condition 3: x0 = shorter side, y0 = longer side; use lower ends for x0 and upper ends for y0
    xlo, xhi, ylo, yhi = a["res"]
    x0lo = min(xlo, ylo)
    y0hi = max(xhi, yhi)
    c3a = 100 * x0lo * x0lo >= 16 * TU2          # x0 >= 0.4 sqrt(T)
    c3b = y0hi * y0hi <= 4 * TU2                 # y0 <= 2 sqrt(T)
    c3c = 100 * xhi * yhi <= 55 * TU2            # x0 y0 <= 0.55 T
    sq = (Fraction(TU2) ** 0.5)
    print(f"condition 3: x0/sqrt(T) >= {x0lo / sq:.6f} (>= 0.4): {'holds' if c3a else 'FAILS'};"
          f" y0/sqrt(T) <= {y0hi / sq:.6f} (<= 2): {'holds' if c3b else 'FAILS'};"
          f" x0*y0/T <= {float(Fraction(xhi * yhi, TU2)):.6f} (<= 0.55): {'holds' if c3c else 'FAILS'}")
    ok &= c3a and c3b and c3c

    print(f"extra test (from place): M * free area = {a.get('check')}")
    print(f"counts: {a.get('counts')}")
    print("ALL CONDITIONS HOLD" if ok else "SOME CONDITION FAILS")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
