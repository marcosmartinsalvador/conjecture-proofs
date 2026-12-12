#!/usr/bin/env python3
"""Test of the two steps of PROOF.md: doubling and the sevenfold step.

It builds both constructions exactly as PROOF.md describes them and checks, with one
function that knows only the definition, that the result is a tight Hamilton
decomposition: every set of three points is a window of exactly one cyclic order, at
exactly one position.

The starting decompositions are made here too: 7 points (the order of Meszka and Rosa
developed modulo 5), 11 points (found by this script's own small search), and whatever
the two steps make out of them.

Usage: python3 check_steps.py        (about half a minute)
"""
from itertools import combinations, permutations, product
from math import comb
import time


# ---------- the definition ----------
def is_decomposition(n, cycles):
    seen = bytearray(comb(n, 3)); count = 0
    for cyc in cycles:
        if len(cyc) != n or sorted(cyc) != list(range(n)):
            return False
        ext = cyc + cyc[:2]
        for j in range(n):
            a, b, c = sorted(ext[j:j + 3])
            if a == b or b == c:
                return False
            r = a + b * (b - 1) // 2 + c * (c - 1) * (c - 2) // 6
            if seen[r]:
                return False
            seen[r] = 1; count += 1
    return count == comb(n, 3)


# ---------- two starting decompositions ----------
def h7():
    row = [5, 0, 6, 1, 4, 3, 2]
    return [[(x + s) % 5 if x < 5 else x for x in row] for s in range(5)]


def h11():
    """One starter 0, x1..x5, -x5..-x1 developed modulo 11, and the orders (i*d mod 11)."""
    for perm in permutations(range(1, 6)):
        for signs in product((1, -1), repeat=5):
            x = [s * v % 11 for s, v in zip(signs, perm)]
            row = [0] + x + [(-v) % 11 for v in reversed(x)]
            cyc = [[(v + s) % 11 for v in row] for s in range(11)]
            cyc += [[i * d % 11 for i in range(11)] for d in range(1, 6) if d != perm[0]]
            if is_decomposition(11, cyc):
                return cyc
    raise SystemExit("no starter found for 11 points")


# ---------- Section 2: triples on three groups ----------
def digits(m):
    v = m % 3; u = (m - 4 * v) // 3
    assert u >= 0 and 3 * u + 4 * v == m
    return [0, 1, 2, 3] * v + [0, 1, 2] * u


def three_groups_2(old):
    w = digits(len(old[0]))
    for g in old:
        for a in range(4):
            yield [2 * g[i] + (lap + bin(a & w[i]).count("1")) % 2
                   for lap in range(2) for i in range(len(g))]


def three_groups_7(old):
    w = digits(len(old[0]))
    for g in old:
        for a in range(7):
            for b in range(7):
                yield [7 * g[i] + (lap + a * w[i] + b * w[i] * w[i]) % 7
                       for lap in range(7) for i in range(len(g))]


# ---------- Section 3: doubling ----------
def zigzag(q):
    return [(i // 2) % q if i % 2 == 0 else (-1 - i // 2) % q for i in range(q)]


def double(old, constant_bits=False):
    m = len(old[0]); q = m - 1; x = zigzag(q); inf = m - 1
    out = list(three_groups_2(old))
    for shift in range(q):
        order = [2 * inf, 2 * inf + 1]
        for j in range(q):
            b = 0 if (q % 2 == 0 or constant_bits) else j % 2
            g = (x[j] + shift) % q
            order += [2 * g + b, 2 * g + 1 - b]
        out.append(order)
    return out


# ---------- Section 4: the sevenfold step ----------
def table(text, shifts):
    rows = []
    for line in text.strip().splitlines():
        p, h, d, s = line.split()
        h = [-1 if ch == "-" else int(ch) for ch in h]
        for slope in ((1, -1) if s == "pm" else (0,)):
            rows.append(([int(ch) for ch in p], h, int(d), slope, shifts))
    return rows

# The tables of PROOF.md, Section 4: labels, heights, advance, slope.
ORDINARY = table("""0543261 0-0-001 1 pm
0213645 0--0011 2 pm
0546312 0-00-00 1 0
0613524 0--0011 2 0""", 7)
SPECIAL = table("""0135462 0-00-00 1 pm
0613425 0--0-00 1 pm
0416253 0-00000 1 0
0246531 0-0-000 1 0""", 7) + table("""1234560 0-0-000 1 0
4560123 0-0-000 1 0
5601234 0-00011 2 0
2345601 0-00111 2 0
0123456 0-00000 1 0""", 1)


def local_list(rows, delta):
    """The windows at one place of a ring, as triples of 0..13 (Section 4, the finite list)."""
    out = []
    for p, h, d, s, shifts in rows:
        h = h + [d + h[0], d + h[1]]
        for j in range(7):
            e = [v - min(h[j:j + 3]) for v in h[j:j + 3]]
            assert max(e) <= 1
            for c in range(shifts):
                out.append(tuple(sorted(7 * v + (p[(j + a) % 7] + c + s * delta * v) % 7
                                        for a, v in enumerate(e))))
    return sorted(out)


def rings(t):
    k = (t - 1) // 2; x = zigzag(2 * k)
    return [[t - 1] + [(v + b) % (2 * k) for v in x] for b in range(k)]


def ring_orders(ring, rows):
    t = len(ring); f = [min(i, t + 7 - i) % 7 for i in range(t)]
    for p, h, d, s, shifts in rows:
        for c in range(shifts):
            yield [7 * ring[(d * u + h[j]) % t] + (p[j] + s * f[(d * u + h[j]) % t] + c) % 7
                   for u in range(t) for j in range(7)]


def sevenfold(old, special=SPECIAL):
    t = len(old[0])
    out = list(three_groups_7(old))
    for n, ring in enumerate(rings(t)):
        out += list(ring_orders(ring, special if n == 0 else ORDINARY))
    return out


def main():
    t0 = time.time()
    mixed = [w for w in combinations(range(14), 3) if w[0] < 7 and w[2] >= 7]
    first = [w for w in combinations(range(14), 3) if w[0] < 7]
    for delta in (1, -1):
        assert local_list(ORDINARY, delta) == mixed and local_list(SPECIAL, delta) == first
    print("tables: the ordinary table gives the 294 mixed triples once each, the special table")
    print("        those and the 35 triples of the first group (329), for both signs      ok")

    H = {7: h7(), 11: h11()}
    assert is_decomposition(7, H[7]) and is_decomposition(11, H[11])
    print("start:  decompositions on 7 and 11 points                                       ok")

    for m in (7, 11, 14, 22, 28, 44):
        H[2 * m] = double(H[m])
        assert is_decomposition(2 * m, H[2 * m]), m
        print(f"double: {m:3d} -> {2*m:3d} points, {len(H[2*m]):5d} orders, every triple once             ok")

    for t in (7, 11, 49, 77):
        H[7 * t] = sevenfold(H[t])
        assert is_decomposition(7 * t, H[7 * t]), t
        print(f"seven:  {t:3d} -> {7*t:3d} points, {len(H[7*t]):5d} orders, every triple once             ok")

    # the two steps one after the other
    assert is_decomposition(98, double(H[49]))
    print("both:     7 ->  49 ->  98 points                                                ok")

    # broken variants must be rejected
    bad = []
    b = [list(c) for c in H[77]]; b[3][5], b[3][11] = b[3][11], b[3][5]
    bad.append(is_decomposition(77, b))                       # two points swapped in one order
    bad.append(is_decomposition(77, H[77][:-1]))              # one order missing
    bad.append(is_decomposition(77, sevenfold(H[11], ORDINARY)))   # ordinary table everywhere
    wrong = [list(r) for r in SPECIAL]; wrong[4] = ([0, 4, 1, 6, 2, 3, 5],) + tuple(wrong[4][1:])
    bad.append(is_decomposition(77, sevenfold(H[11], [tuple(r) for r in wrong])))  # a changed row
    bad.append(is_decomposition(28, double(H[14], constant_bits=True)))   # no alternating bits, q odd
    assert not any(bad), bad
    print("broken: five deliberately wrong variants are all rejected                       ok")
    print(f"ALL PASS ({time.time() - t0:.0f} s)")


if __name__ == "__main__":
    main()
