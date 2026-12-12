"""Check the JSON lines on stdin using edge coverage and the Euler characteristic."""

import argparse
import json
import sys


def check_layer(m, n, rot, covered):
    assert len(rot) == m+n
    turn = {}
    for u, row in enumerate(rot):
        assert len(row) == len(set(row))
        for i, v in enumerate(row):
            assert 0 <= v < m+n and (v < m) != (u < m)
            turn[v, u] = row[i-1]
            if u < m:
                edge = u*n + v-m
                assert not covered[edge], (u, v)
                covered[edge] = 1
    assert all((v, u) in turn for u, v in turn)

    # Count components with an edge. Isolated vertices need no drawing.
    unseen = {u for u, row in enumerate(rot) if row}
    vertices = len(unseen)
    components = 0
    while unseen:
        components += 1
        stack = [unseen.pop()]
        while stack:
            for v in rot[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    stack.append(v)

    edges = len(turn)//2
    faces = 0
    while turn:
        faces += 1
        (u, v), w = turn.popitem()
        start = (u, v)
        u, v = v, w
        while (u, v) != start:
            u, v = v, turn.pop((u, v))
    assert vertices - edges + faces == 2*components, (vertices, edges, faces, components)


def verify(m, n, rotations):
    assert min(m, n) >= 1 and m+n >= 3
    covered = bytearray(m*n)
    count = 0
    for rot in rotations:
        check_layer(m, n, rot, covered)
        count += 1
    assert all(covered)
    bound = 2*(m+n)-4
    assert (count-1)*bound < m*n <= count*bound
    return count


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable checks.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    print(verify(args.m, args.n, map(json.loads, sys.stdin)), "planar layers")
