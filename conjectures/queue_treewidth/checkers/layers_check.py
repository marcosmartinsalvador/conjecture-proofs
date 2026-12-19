"""Second review, own code: the layer structure of Section 2 of PROOF.md.

Roles 0..m-1 stand in the same order in every copy.  A homogeneous family
of copies is fixed by one "pattern": how the roles of a copy with smaller
index interleave with the roles of a copy with larger index.  For every
pattern in which all roles increase with the copy index, and which can be
realised by three copies at once, check what the proof claims:

  * for roles v < w either every copy of v precedes every copy of w, or
    v_i < w_i < v_j < w_j for all i < j ("same layer");
  * "same layer" is an equivalence relation with convex classes;
  * layers are ordered blocks, and inside a layer the copies come one
    after another in copy order;
  * a single extra vertex z that stands on the same side of each role in
    every copy is never inside a layer.

Transitivity of an order involves three elements, hence at most three
copies, so three copies decide every number of copies.

Run with assertions on:  python3 layers_check.py
"""
from itertools import combinations


def patterns(m):
    """All interleavings of copy a (roles 0..m-1) and copy b (roles 0..m-1)."""
    for places in combinations(range(2 * m), m):
        seq, ia, ib = [], 0, 0
        places = set(places)
        for p in range(2 * m):
            if p in places:
                seq.append(("a", ia)); ia += 1
            else:
                seq.append(("b", ib)); ib += 1
        yield seq


def order_on_copies(m, seq, copies):
    """Return the linear order on (copy, role), or None if inconsistent."""
    pos = {x: i for i, x in enumerate(seq)}

    def less(x, y):
        (i, v), (j, w) = x, y
        if i == j:
            return v < w
        if i < j:
            return pos[("a", v)] < pos[("b", w)]
        return pos[("b", v)] < pos[("a", w)]

    items = [(i, v) for i in range(copies) for v in range(m)]
    # count predecessors; a strict total order has ranks 0..N-1
    rank = {x: sum(less(y, x) for y in items if y != x) for x in items}
    if sorted(rank.values()) != list(range(len(items))):
        return None
    order = sorted(items, key=rank.get)
    for a in range(len(order)):
        for b in range(a + 1, len(order)):
            if not less(order[a], order[b]):
                return None
    return order


def check(m):
    seen = good = 0
    for seq in patterns(m):
        pos = {x: i for i, x in enumerate(seq)}
        seen += 1
        if any(pos[("a", v)] > pos[("b", v)] for v in range(m)):
            continue  # some role decreases: handled in the proof by nested edges
        order = order_on_copies(m, seq, 3)
        if order is None:
            continue
        good += 1
        place = {x: i for i, x in enumerate(order)}
        same = [[False] * m for _ in range(m)]
        for v in range(m):
            same[v][v] = True
            for w in range(v + 1, m):
                together = pos[("a", w)] < pos[("b", v)]  # w_i < v_j for i < j
                apart = all(place[(i, v)] < place[(j, w)]
                            for i in range(3) for j in range(3))
                assert together != apart
                if together:
                    assert all(place[(i, v)] < place[(i, w)] < place[(j, v)] < place[(j, w)]
                               for i in range(3) for j in range(i + 1, 3))
                same[v][w] = same[w][v] = together
        for v in range(m):
            for w in range(m):
                for y in range(m):
                    if same[v][w] and same[w][y]:
                        assert same[v][y]            # transitive
                    if v < w < y and same[v][y]:
                        assert same[v][w] and same[w][y]   # convex
        layer, cur = [], -1
        for v in range(m):
            if v == 0 or not same[v - 1][v]:
                cur += 1
            layer.append(cur)
        key = [(layer[v], i, v) for (i, v) in order]
        assert key == sorted(key)                    # blocks per layer, per copy
        # the vertex z: before all copies of a role, or after all of them
        for cut in range(m + 1):          # z after roles < cut, before roles >= cut
            zpos = []
            for i in range(3):
                lo = max([place[(i, v)] for v in range(cut)], default=-1)
                hi = min([place[(i, v)] for v in range(cut, m)], default=3 * m)
                zpos.append((lo, hi))
            lo = max(l for l, _ in zpos)
            hi = min(h for _, h in zpos)
            if lo < hi:                   # such a z exists in the order
                assert all((layer[v] != layer[w]) for v in range(cut)
                           for w in range(cut, m))
    return seen, good


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for m in range(1, 8):
        seen, good = check(m)
        print(f"roles {m}: {seen} interleavings, {good} homogeneous increasing families, all as claimed")
