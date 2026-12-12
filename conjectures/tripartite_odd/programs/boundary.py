"""Section 9. Two direct constructions, with vertices numbered part by part."""
from itertools import product


def largest_ratio(k, r):
    d = 2*k-1
    for i in range(d):
        base = [0]
        for j in range(k):
            base.extend([1+(i+j) % d, 1+d+(i-j) % d])
        for a, b in product(range(r), repeat=2):
            for_part = a, b, (a+b) % r
            yield [v*r+for_part[int(v > 0) + int(v > d)] for v in base]


# Each cycle has been oriented so the first edge goes from A to B.
FIVE = [(0, 2, 4, 3, 6), (1, 3, 7, 2, 6), (1, 2, 5, 0, 4), (0, 3, 5, 1, 7)]


def starter(k, r):
    if k % 2:
        for i, j in product(range(r), repeat=2):
            yield i, r+j, 2*r+(i+j) % r
    else:
        half = r//2
        for i, j in product(range(half), repeat=2):
            choices = i, j, (i+j) % half
            for w in FIVE:
                yield tuple(v*half+choices[int(v >= 2)+int(v >= 4)] for v in w)


def equal_small(k, r):
    assert (k+1)*r <= 2*r*r and (k-1)*r % 2 == 0
    base = 1 if k % 2 else 2
    offsets = [i for i in range(1, r) if k % 2 or i != r//2]
    h = (k-base)//2
    assert len(offsets) >= h
    for u, v, *tail in starter(k, r):
        w = [v]
        for l, b in enumerate(offsets[:h]):
            t = (2+base+2*l)*r + (u+v) % r
            w.extend([t, (u+b) % r, t+r, r+(v+b) % r])
        yield w+[u]+tail[::-1]


def check(k, sizes, words):
    r, s, t = sizes
    a, b, c = range(r), range(r, r+s), range(r+s, r+s+t)
    edges = {(u, v) for x, y in ((a, b), (a, c), (b, c)) for u, v in product(x, y)}
    for w in words:
        assert len(w) == len(set(w)) == 2*k+1
        for u, v in zip(w, w[1:]+w[:1]):
            edges.remove((min(u, v), max(u, v)))
    assert not edges


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required, run without -O")
    for k in range(4, 17):
        for r in range(1, 15):
            if r <= 6:
                check(k, (r, (2*k-1)*r, (2*k-1)*r), largest_ratio(k, r))
            if (k+1)*r <= 2*r*r and (k-1)*r % 2 == 0:
                check(k, (r, r, k*r), equal_small(k, r))
    print("Both boundary formulas passed at all odd lengths from 9 to 33.")
