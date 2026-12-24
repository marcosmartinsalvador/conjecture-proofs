"""Build the packing of n^n bricks (n - 1 sides equal to a, one side b >= a) in the cube of side
(n - 1) a + b from the rule on the page, with whole numbers, and compare every pair of bricks.

    python3 pack.py            n = 1, ..., 5 and several choices of a <= b; then the same rule with b < a,
                               which is not part of the theorem: it works up to n = 5 and fails for n = 6
    python3 pack.py 3 2 5      print the bricks for n = 3, a = 2, b = 5: smallest corner and sides
"""
import itertools
import sys


def long_axis(x):
    """axis i has the point n*x_i + i; G(point) = n * (number of smaller points) - point; least G wins"""
    n = len(x)
    points = [n * x[i] + i for i in range(n)]
    return min(range(n), key=lambda i: n * sum(p < points[i] for p in points) - points[i])


def bricks(n, a, b):
    """one brick (corner, sides) per cell; on every line of n cells the bricks stand one after the other"""
    out = []
    axis = {x: long_axis(x) for x in itertools.product(range(n), repeat=n)}
    for x in axis:
        corner = []
        for k in range(n):
            before = [x[:k] + (t,) + x[k + 1:] for t in range(x[k])]
            corner.append(sum(b if axis[y] == k else a for y in before))
        out.append((corner, [b if axis[x] == k else a for k in range(n)]))
    return out


def check(n, a, b):
    """every brick is in the cube, and every two bricks are apart on some axis"""
    B = bricks(n, a, b)
    side = (n - 1) * a + b
    assert len(B) == n ** n
    assert all(0 <= c and c + s <= side for p, q in B for c, s in zip(p, q))
    I = [tuple((c, c + s) for c, s in zip(p, q)) for p, q in B]
    for i, u in enumerate(I):
        for v in I[:i]:
            for (s, e), (t, f) in zip(u, v):
                if e <= t or f <= s:
                    break
            else:
                return False
    return True


if __name__ == '__main__':
    if len(sys.argv) == 4:
        for p, q in bricks(*map(int, sys.argv[1:])):
            print('corner', *p, ' sides', *q)
    else:
        for n in range(1, 6):
            for a, b in ((1, 1), (3, 4), (2, 3), (1, 2), (1, 5), (3, 100)):
                print(f'n = {n}, a = {a}, b = {b}: {n ** n} bricks,', 'no overlap' if check(n, a, b) else 'OVERLAP')
        print('One shorter side, the same rule:')
        for n in range(2, 6):
            print(f'n = {n}, a = 4, b = 3: {n ** n} bricks,', 'no overlap' if check(n, 4, 3) else 'OVERLAP')
        B = dict(zip(itertools.product(range(6), repeat=6), bricks(6, 4, 3)))
        (p, q), (r, s) = B[1, 2, 4, 1, 2, 4], B[1, 3, 4, 0, 2, 3]
        common = [min(c + u, d + v) - max(c, d) for c, u, d, v in zip(p, q, r, s)]
        print('n = 6, a = 4, b = 3: two bricks that share a box with the sides', *common)
