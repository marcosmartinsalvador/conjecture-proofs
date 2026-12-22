"""Exclude four triangles by exhausting the three possible matching types."""
from itertools import combinations

ALL = sum(1 << (12*i+j) for i, j in combinations(range(12), 2))


def edges(vertices):
    return sum(1 << (12*i+j) for i, j in combinations(vertices, 2))


def matching(weights):
    blocks = [list(range(i, i+3)) for i in range(0, 12, 3)]
    result = 0
    pairs = (((0,1), (2,3)), ((0,2), (1,3)), ((0,3), (1,2)))
    for k, opposite in zip(weights, pairs):
        for i, j in opposite:
            for _ in range(k):
                result |= edges((blocks[i].pop(), blocks[j].pop()))
    assert not any(blocks)
    return result


def partitions(vertices, allowed):
    if not vertices:
        yield 0
        return
    x = vertices[0]
    for i, j in combinations(vertices[1:], 2):
        triangle = edges((x, i, j))
        if triangle & ~allowed:
            continue
        rest = [y for y in vertices if y not in (x, i, j)]
        for night in partitions(rest, allowed):
            yield triangle | night


def completes(todo, nights):
    if not todo:
        return True
    bit = todo & -todo
    for night in nights:
        if night & bit and not night & ~todo and completes(todo ^ night, nights):
            return True
    return False


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    first = sum(edges(range(i, i+3)) for i in range(0, 12, 3))
    for weights in [(3,0,0), (2,1,0), (1,1,1)]:
        todo = ALL ^ first ^ matching(weights)
        nights = list(partitions(list(range(12)), todo))
        assert not completes(todo, nights)
        print(weights, len(nights), "possible second nights, no completion")
