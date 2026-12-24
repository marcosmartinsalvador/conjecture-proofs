#!/usr/bin/env python3
"""Part 1: replay trace.txt exactly and write the free boxes left after the squares 1/2 .. 1/(m-1).

Every length is p + q*b with p, q rational (fractions.Fraction) and
b = (pi^2/6 - 1)/a.  Signs of such numbers are decided with a proved rational
enclosure of pi (Machin's formula, alternating-series bounds), so every
comparison below is a proof, not a floating-point guess.

Output (default part1_boxes.txt): one line per free box, "xlo xhi ylo yhi",
integers in units of 2^-112, with xlo <= x <= xhi and ylo <= y <= yhi.

Usage: python3 replay.py [trace.txt] [part1_boxes.txt]
"""
import sys
from fractions import Fraction as F

FRAC_BITS = 112          # fixed-point unit of Part 2 is 2^-112
TERMS = 80               # series terms; error far below 2^-200


def arctan_inv_bounds(k, terms):
    """Rational lo <= arctan(1/k) <= hi for an integer k >= 2.

    The series x - x^3/3 + x^5/5 - ... alternates with decreasing terms for
    0 < x < 1, so consecutive partial sums enclose the limit."""
    x = F(1, k)
    s = F(0)
    sums = []
    for i in range(terms + 1):
        s += (-1) ** i * x ** (2 * i + 1) / (2 * i + 1)
        sums.append(s)
    a, b = sums[-2], sums[-1]
    return min(a, b), max(a, b)


def pi_bounds():
    """pi = 16 arctan(1/5) - 4 arctan(1/239) (Machin), enclosed rationally."""
    l5, u5 = arctan_inv_bounds(5, TERMS)
    l239, u239 = arctan_inv_bounds(239, TERMS)
    return 16 * l5 - 4 * u239, 16 * u5 - 4 * l239


def dyadic_floor(x, bits):
    return F((x.numerator << bits) // x.denominator, 1 << bits)


def dyadic_ceil(x, bits):
    return F(-((-x.numerator << bits) // x.denominator), 1 << bits)


class Ctx:
    """The number a and a rational enclosure blo < b < bhi."""

    def __init__(self, a):
        self.a = a
        plo, phi = pi_bounds()
        assert 0 < plo < phi and phi - plo < F(1, 10 ** 100)
        blo = (plo * plo / 6 - 1) / a
        bhi = (phi * phi / 6 - 1) / a
        # Widen to short dyadic numbers: still a proved enclosure, faster arithmetic.
        self.blo = dyadic_floor(blo, 400)
        self.bhi = dyadic_ceil(bhi, 400)
        assert 0 < self.blo < self.bhi


class Len:
    """The exact number p + q*b."""
    __slots__ = ("p", "q")

    def __init__(self, p, q=F(0)):
        self.p, self.q = F(p), F(q)

    def __sub__(self, o):
        return Len(self.p - o.p, self.q - o.q)

    def is_zero(self):
        return self.p == 0 and self.q == 0

    def enclose(self, ctx):
        """Rational lo <= value <= hi."""
        u = self.p + self.q * ctx.blo
        v = self.p + self.q * ctx.bhi
        return (u, v) if u <= v else (v, u)

    def sign(self, ctx):
        """Proved sign: -1, 0 or +1.  Raises if the enclosure cannot decide."""
        if self.q == 0:
            return (self.p > 0) - (self.p < 0)
        lo, hi = self.enclose(ctx)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        raise ArithmeticError("sign not decided by the enclosure of pi")


def area_poly(x, y):
    """(px + qx b)(py + qy b) as coefficients of 1, b, b^2."""
    return (x.p * y.p, x.p * y.q + x.q * y.p, x.q * y.q)


def replay(trace_path):
    with open(trace_path) as fh:
        lines = fh.read().split("\n")
    num, den, m = map(int, lines[0].split())
    a = F(num, den)
    ctx = Ctx(a)
    steps = [tuple(map(int, ln.split())) for ln in lines[1:] if ln.strip()]
    assert len(steps) == m - 2, "need one line per square n = 2 .. m-1"

    # Step 1: the starting box (a, b) with id 0.
    boxes = {0: (Len(a), Len(0, 1))}
    sq_area = F(0)
    for idx, (bid, cut) in enumerate(steps):
        n = idx + 2
        s = Len(F(1, n))
        # Step 2: take the named box; the square must fit in its corner.
        x, y = boxes.pop(bid)
        rx, ry = x - s, y - s
        if rx.sign(ctx) < 0 or ry.sign(ctx) < 0:
            raise AssertionError(f"square 1/{n} does not fit in box {bid}")
        # Step 3: the two boxes that are left (guillotine cut through the corner).
        if cut == 1:
            new = [(rx, y), (s, ry)]
        elif cut == 0:
            new = [(rx, s), (x, ry)]
        else:
            raise AssertionError(f"bad cut {cut} for n = {n}")
        for k, (u, v) in enumerate(new):
            if u.is_zero() or v.is_zero():
                continue                    # a side exactly zero: dropped
            assert u.sign(ctx) > 0 and v.sign(ctx) > 0
            boxes[2 * (n - 2) + 1 + k] = (u, v)
        sq_area += F(1, n * n)

    # Step 4: exact area identity, as polynomials in the symbol b:
    #   sum of free-box areas + sum of square areas == a*b.
    c0, c1, c2 = sq_area, F(0), F(0)
    for x, y in boxes.values():
        p0, p1, p2 = area_poly(x, y)
        c0, c1, c2 = c0 + p0, c1 + p1, c2 + p2
    assert (c0, c1, c2) == (0, a, 0), "areas do not add up"
    return ctx, m, boxes, sq_area


def main():
    trace = sys.argv[1] if len(sys.argv) > 1 else "trace.txt"
    out = sys.argv[2] if len(sys.argv) > 2 else "part1_boxes.txt"
    ctx, m, boxes, sq_area = replay(trace)
    scale = 1 << FRAC_BITS
    rows = []
    for bid in sorted(boxes):
        x, y = boxes[bid]
        xl, xh = x.enclose(ctx)
        yl, yh = y.enclose(ctx)
        # Step 5: outward rounding to the fixed-point grid of Part 2.
        rows.append(((xl.numerator * scale) // xl.denominator,
                     -((-xh.numerator * scale) // xh.denominator),
                     (yl.numerator * scale) // yl.denominator,
                     -((-yh.numerator * scale) // yh.denominator)))
    with open(out, "w") as fh:
        fh.write(f"# free boxes after squares 2..{m - 1}; units 2^-{FRAC_BITS}; xlo xhi ylo yhi\n")
        fh.write(f"{m} {len(rows)}\n")
        for r in rows:
            fh.write(" ".join(map(str, r)) + "\n")
    # Free area = pi^2/6 - 1 - sum_{n<m} 1/n^2, enclosed with the bounds of b.
    flo = ctx.a * ctx.blo - sq_area
    fhi = ctx.a * ctx.bhi - sq_area
    print(f"replay OK: {m - 2} squares fit, areas add up exactly")
    print(f"free boxes: {len(rows)}; free area in [{float(flo):.15e}, {float(fhi):.15e}]")
    print(f"m * free area = {float(flo * m):.12f}")
    print(f"wrote {out}")


if __name__ == "__main__":
    main()
