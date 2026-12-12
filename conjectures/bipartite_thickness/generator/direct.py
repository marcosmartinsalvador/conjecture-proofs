"""Independent check from the unordered row neighbourhoods with NetworkX."""

import json
import math
import sys
from fractions import Fraction

import networkx as nx


def check(m, n, rotations):
    required = nx.complete_bipartite_graph(m, n)
    count = 0
    for rot in rotations:
        graph = nx.Graph()
        for u in range(m):
            for v in rot[u]:
                assert u < v and required.has_edge(u, v)
                required.remove_edge(u, v)
                graph.add_edge(u, v)
        assert nx.check_planarity(graph)[0]
        count += 1
    assert required.number_of_edges() == 0
    assert count == math.ceil(Fraction(m*n, 2*(m+n-2)))
    return count


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable checks.")
    m, n = map(int, sys.argv[1:])
    print(check(m, n, map(json.loads, sys.stdin)), "planar layers")
