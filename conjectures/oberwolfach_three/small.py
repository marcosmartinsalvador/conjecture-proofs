"""Finite starters for orders 9 through 100."""
from functools import lru_cache
from pathlib import Path

from rotate import develop, edges_of


# Two starters for the permutation (0 1 2)(3 4 5)(6 7 8)(9 10 11).
THIRTEEN = {
    (3, 3, 7): [[0, 2, 11, 1, 3, 8, 4, 9, 7, 12, 5, 6, 10],
                [0, 3, 4, 1, 6, 7, 2, 9, 5, 8, 11, 10, 12]],
    (3, 4, 6): [[0, 2, 11, 1, 3, 12, 8, 4, 7, 6, 9, 5, 10],
                [0, 3, 4, 1, 6, 5, 7, 2, 9, 8, 10, 11, 12]],
    (3, 5, 5): [[0, 2, 9, 4, 8, 10, 5, 11, 1, 3, 6, 7, 12],
                [0, 3, 4, 1, 6, 2, 8, 9, 5, 7, 10, 11, 12]],
}


@lru_cache(None)
def starters():
    result = {}
    with Path(__file__).with_name("small.txt").open() as f:
        for line in f:
            n, a, b, c, data = line.split()
            n, a, b, c = map(int, (n, a, b, c))
            key = tuple(sorted((a + (n % 4 == 1), b, c)))
            assert sum(key) == n and key not in result
            result[key] = a, b, bytes.fromhex(data)
    return result


def small(sizes):
    a, b, c = sizes
    if sizes == (3, 3, 3):
        for dx, dy in [(1, 0), (0, 1), (1, 1), (1, 2)]:
            yield [[3 * ((i * dx + j * dy) % 3) + (i * dy - j * dx) % 3
                    for i in range(3)] for j in range(3)]
    elif sizes in THIRTEEN:
        for starter in THIRTEEN[sizes]:
            for i in range(3):
                t = [3 * (x // 3) + (x + i) % 3 if x < 12 else x for x in starter]
                yield [t[:a], t[a:a+b], t[a+b:]]
    else:
        u, v, t = starters()[sizes]
        yield from develop(sum(sizes), edges_of([t[:u], t[u:u+v], t[u+v:]]))
