#!/usr/bin/env python3
"""Simple symmetric Venn diagrams for a prime number n of curves: build, check from scratch, draw.

    python3 venn.py 11 13 17          build the diagram for each n and check it
    python3 venn.py --draw 11 a.svg   the same, and write a picture

The diagram is a sequence of orders of the n curves, from the innermost to the outermost along a ray that turns
around the centre. One step swaps two neighbours in the order. The curve i is the graph r = 1 + (place of i).
"""
import math
import sys

sys.setrecursionlimit(100000)

# ---- the rule (PROOF.md, sections 3 and 4) ----------------------------------------------------


def thin_out(c):
    """The gaps left when, in every run of ends at distance 2, every other end is taken away. Returns [(gap, index)]."""
    k = len(c)
    s = next(j for j in range(k) if c[j] != 2)
    p = [(c[(s + j) % k], (s + j) % k) for j in range(k)]
    out, j, carry = [], 0, 0
    while j < k:
        a, i = p[j]
        if a != 2:
            out.append((a + carry, i))
            carry = 0
            j += 1
        elif j + 1 < k and p[j + 1][0] == 2:
            out.append((4, p[j + 1][1]))
            j += 2
        else:
            carry = 2
            j += 1
    if carry:
        out[0] = (out[0][0] + 2, out[0][1])
    return out


def strong(q):
    y, r = q[0], q[1:]
    if y < 5:
        return False
    below = lambda s: all(a < y for a in s)
    k = 0
    while k < len(r) and r[k] == 4:
        k += 1
    if k < len(r):
        if r[k] == y and below(r[k + 1:]):
            return True                                             # (C)
        if r[k] == y + 1 and r[k + 1:k + 2] == [3] and below(r[k + 1:]):
            return True                                             # (B)
    if r[:1] == [3]:
        k = 1
        while k < len(r) and r[k] == 4:
            k += 1
        if k < len(r) and r[k] == y and r[k + 1:k + 2] == [3] and below(r[k + 1:]):
            return True                                             # (D)
    return False


def allowed(q):
    y, r = q[0], q[1:]
    if any(a > y for a in r):
        return False
    if r[:1] != [3]:
        return True
    k = 1
    while k < len(r):
        if r[k] == y and r[k + 1:k + 2] != [3]:
            return False
        if r[k] != 4:
            break
        k += 1
    return True


def pick(c):
    """Which block is picked, for the cyclic list c of block sizes (index into c)."""
    t = thin_out(c)
    q = [a for a, _ in t]
    rot = lambda i: q[i:] + q[:i]
    s = [i for i in range(len(q)) if strong(rot(i))]
    assert len(s) <= 1
    i = s[0] if s else max((i for i in range(len(q)) if allowed(rot(i))), key=rot)
    return t[i][1]


# ---- the walk (section 2) ---------------------------------------------------------------------

SMALL = {2: [0], 3: [0, 1], 5: [0, 2, 1, 2, 1, 3], 7: [0, 2, 1, 3, 2, 4, 3, 2, 1, 3, 4, 3, 2, 1, 2, 4, 3, 5]}


def picked_first(n, y, p):
    """Is the block 1..y picked in the set {1, y+1} + p?"""
    s = {1, y + 1} | p
    starts = [a for a in range(1, n + 1) if a in s and (a - 1 if a > 1 else n) not in s]
    sizes = [(starts[(j + 1) % len(starts)] - a - 1) % n + 1 for j, a in enumerate(starts)]
    assert starts[0] == 1 and sizes[0] == y
    return pick(sizes) == 0


def walk(n):
    """The places (0, 1, ...) at which neighbours are swapped, for one n-th of the turn."""
    if n in SMALL:
        return list(range(n)), SMALL[n]
    memo = {}

    def el(y, p):
        if (y, p) not in memo:
            memo[y, p] = picked_first(n, y, p)
        return memo[y, p]

    def q(y, p):                                                    # pairs (moved out, moved in)
        if y >= 3 and el(y - 1, p):
            a, b = q(y - 1, p), q(y - 1, p | {y + 1})
            return a + [(x, y + 1) for x in range(y - 1, 1, -1)] + [(y, y + 1)] + [(v, u) for u, v in reversed(b)]
        return [(x, y + 1) for x in range(y, 1, -1)]

    pairs = q(n - 2, frozenset()) + [(1, n - 1)] + [(x, n) for x in range(n - 2, 0, -1)]
    order, places = list(range(1, n + 1)), []
    for a, b in pairs:
        k = order.index(a)
        assert order[k + 1] == b
        order[k], order[k + 1] = b, a
        places.append(k)
    return list(range(1, n + 1)), places


# ---- the check, which knows nothing of the rule -----------------------------------------------


def check(n, start, places):
    """Go all the way round, n times the same swaps, and see that every set of curves is made exactly once.

    A set is "made" when it becomes the set of the k innermost curves. If the walk closes up and each set other than
    the empty and the full one is made once, then the points outside exactly these curves form one connected region. So all 2^n
    regions are there, each in one piece; and as only two neighbours meet at a time, the diagram is simple.
    The curves are turns of one curve if the order after one n-th of the way is the first order with c added to
    every name, for a c prime to n."""
    assert (2 ** n - 2) % n == 0 and len(places) == (2 ** n - 2) // n
    order = [a % n for a in start]
    first, made = list(order), bytearray(2 ** n)
    shift = None
    for turn in range(n):
        for k in places:
            order[k], order[k + 1] = order[k + 1], order[k]
            x = 0
            for a in order[:k + 1]:
                x |= 1 << a
            assert not made[x], "a set is made twice"
            made[x] = 1
        if turn == 0:
            shift = (order[0] - first[0]) % n
            assert math.gcd(shift, n) == 1 and order == [(a + shift) % n for a in first]
    assert order == first and sum(made) == 2 ** n - 2
    return shift


# ---- the picture ------------------------------------------------------------------------------


def draw(n, start, places, path, size=1200):
    """Every crossing sits at the radius given by its place in the order. Its angle is found by moving each crossing to
    the average angle of the four next to it on its two curves, again and again, never past one of them."""
    m = len(places)
    order = [a % n for a in start]
    on = [[] for _ in range(n)]                                     # the crossings on each curve, as numbers 0 .. nm - 1
    for g in range(n * m):
        k = places[g % m]
        for a in (order[k], order[k + 1]):
            on[a].append(g)
        order[k], order[k + 1] = order[k + 1], order[k]
    back, ahead = [[] for _ in range(m)], [[] for _ in range(m)]    # neighbours as (crossing, turns to add)
    for c in on:
        for j, g in enumerate(c):
            if m <= g < 2 * m or n == 2:
                for h, store in ((c[j - 1] - (n * m if j == 0 else 0), back), (c[(j + 1) % len(c)] + (n * m if j + 1 == len(c) else 0), ahead)):
                    store[g % m].append((h % m, h // m - g // m))
    angle = [j / m for j in range(m)]                               # in n-ths of a turn
    for _ in range(4000):
        for j in range(m):
            lo = max(angle[h] + t for h, t in back[j])
            hi = min(angle[h] + t for h, t in ahead[j])
            mean = sum(angle[h] + t for h, t in back[j] + ahead[j]) / 4
            pad = 0.2 * (hi - lo)
            angle[j] = min(max(mean, lo + pad), hi - pad)
    rin, rout = 0.30, 0.97
    c0 = size / 2

    def point(g):
        t = 2 * math.pi * (g // m + angle[g % m]) / n - math.pi / 2
        r = c0 * (rin + (rout - rin) * (places[g % m] + 0.5) / (n - 1))
        return c0 + r * math.cos(t), c0 + r * math.sin(t)

    curves = []
    for c in on:
        pts = [point(g) for g in c]
        k = len(pts)
        s = ["M%.1f %.1f" % pts[0]]
        for j in range(k):
            (x0, y0), (x1, y1), (x2, y2), (x3, y3) = pts[j - 1], pts[j], pts[(j + 1) % k], pts[(j + 2) % k]
            d0, d1, d2 = math.hypot(x1 - x0, y1 - y0), math.hypot(x2 - x1, y2 - y1), math.hypot(x3 - x2, y3 - y2)
            u, v = d1 / (3 * (d0 + d1)), d1 / (3 * (d1 + d2))
            s.append("C%.1f %.1f %.1f %.1f %.1f %.1f" % (x1 + (x2 - x0) * u, y1 + (y2 - y0) * u, x2 - (x3 - x1) * v, y2 - (y3 - y1) * v, x2, y2))
        curves.append("".join(s) + "Z")
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" role="img">' % (size, size),
           "<title>A simple symmetric Venn diagram with %d curves</title>" % n,
           '<rect width="100%" height="100%" fill="#ffffff"/>']
    for d in curves:
        out.append('<path d="%s" fill="#2f5d8a" fill-opacity="%.3f" stroke="#24384d" stroke-width="%.1f" stroke-linejoin="round"/>'
                   % (d, 0.9 / n, size / (n * 120)))
    out += ['<path d="%s" fill="none" stroke="#d1495b" stroke-width="%.1f" stroke-linejoin="round"/>' % (curves[0], size / (n * 45)), "</svg>"]
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    args = sys.argv[1:]
    if args[:1] == ["--draw"]:
        n = int(args[1])
        start, places = walk(n)
        check(n, start, places)
        draw(n, start, places, args[2])
    else:
        for n in map(int, args or ["2", "3", "5", "7", "11", "13"]):
            start, places = walk(n)
            c = check(n, start, places)
            print(f"n = {n}: {2 ** n - 2} crossings, all {2 ** n} regions once, no point on three curves, "
                  f"each n-th of a turn moves curve i to curve i + {c} (mod n)", flush=True)
