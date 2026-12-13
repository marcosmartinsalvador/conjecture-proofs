"""Exclude OP(3,3,5) by exhaustive exact cover, up to relabelling night one."""
from itertools import combinations, permutations

people = set(range(11))


def mask(t):
    return sum(1 << (11 * x + y) for x, y in
               (sorted((t[i - 1], v)) for i, v in enumerate(t)))


def all_nights():
    for five in combinations(people, 5):
        six = people.difference(five)
        first = min(six)
        for pair in combinations(six - {first}, 2):
            triangles = mask((first,) + pair) | mask(tuple(six.difference(pair, [first])))
            for p in permutations(five[1:]):
                if p[0] < p[-1]:
                    yield triangles | mask((five[0],) + p)


def cover(left, options):
    if not left:
        return True
    bit = left & -left
    for night in options:
        if bit & night and cover(left ^ night, [x for x in options if not x & night]):
            return True
    return False


if __name__ == "__main__":
    first = mask((0, 1, 2)) | mask((3, 4, 5)) | mask((6, 7, 8, 9, 10))
    complete = sum(1 << (11 * x + y) for x, y in combinations(range(11), 2))
    remaining = complete ^ first
    options = [x for x in all_nights() if not first & x]
    print(len(options), "possible individual further nights")
    if cover(remaining, options):
        raise AssertionError("found a completion")
    print("No completion of OP(3,3,5)")
