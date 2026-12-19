"""Generate the graphs and tree decompositions of Section 1 at given sizes.

The proof chooses sizes far beyond materialization. Use explicit height,
branching and copy counts here to inspect finite subgraphs.
"""
import argparse
from itertools import combinations
import json


def instance(k, height, branching, copies):
    """The root is 0. Bag i introduces vertex i. Parents precede children."""
    if min(k, branching, copies) < 1 or height < 0:
        raise ValueError("need positive k, branching and copies, and height >= 0")
    parents, bags, edges = [None], [[0]], []

    def introduce(parent, face):
        i = len(bags)
        parents.append(parent)
        bags.append([*face, i])
        edges.extend([v, i] for v in face)
        return i

    # Contract the singleton root bag of each H with the connecting edge bag.
    # Only the private root is available for requests at depth zero in H.
    level = [(introduce(0, [0]),) for _ in range(copies)]
    for _ in range(height):
        children = []
        for bag in level:
            for size in range(1, min(k, len(bag)) + 1):
                for face in combinations(bag, size):
                    for _ in range(branching):
                        x = introduce(bag[-1], face)
                        children.append((*face, x))
        level = children
    return dict(order=len(bags), edges=edges, bags=bags, parents=parents)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("k", "height", "branching", "copies"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    print(json.dumps(instance(**vars(args))))
