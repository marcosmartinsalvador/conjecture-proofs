"""Generate F_d and bags at explicit sizes. Use small multiplicities for tests."""
from argparse import ArgumentParser
from itertools import product
import json


def parameters(k):
    if k < 2:
        raise ValueError("k must be at least two")
    m, U = (k-1).bit_length(), k*k
    g, a = k//4, 2*m+1
    d = k//(2*(a+1))
    return g, a, d, 2*(2*g+1)*U*U+1


def graph(g, a, d, branches):
    if min(g, a, branches) < 1 or d < 0:
        raise ValueError("need positive g, a, branches and nonnegative d")
    bags, parents, rows, columns, edges = [], [], [], [], []

    def bag(parent, vertices):
        parents.append(parent)
        bags.append(list(vertices))
        return len(bags)-1

    def visit(h, parent, retained):
        start = len(rows)+len(columns)
        if h == 0:
            columns.append(start)
            bag(parent, (*retained, start))
            edges.extend((x, start) for x in retained)
            return
        old = tuple(range(start, start+2*g))
        rows.extend(old)
        root = bag(parent, retained+old)
        for _ in range(branches):
            z = len(rows)+len(columns)
            rows.append(z)
            node = bag(root, retained+old+(z,))
            for choice in product(old, repeat=a):
                visit(h-1, node, retained+(z,)+tuple(dict.fromkeys(choice)))

    visit(d, None, ())
    return dict(order=len(rows)+len(columns), edges=edges, bags=bags,
                parents=parents, rows=rows, columns=columns)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in ("g", "a", "d", "branches"):
        parser.add_argument(name, type=int)
    print(json.dumps(graph(**vars(parser.parse_args()))))
