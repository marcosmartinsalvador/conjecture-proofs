#!/usr/bin/env python3
"""Independent verifier of an orientable embedding of a complete multipartite graph.

A rotation system is a dict  vertex -> list of neighbours  (the cyclic order around
the vertex).  This file does not use the construction code.

    check_tripartite(rot, l, m, n)  ->  report dict, report["ok"] is True iff
        (1) the graph is exactly K_{l,m,n}: two vertices are adjacent iff they lie in
            different parts, where the parts (the classes of "not adjacent") have
            sizes l, m, n in some order; every list names each neighbour exactly once;
        (2) the graph is connected;
        (3) tracing faces with the rule "arriving at v from u, leave by the successor
            of u in the rotation at v" gives F faces, and V - E + F = 2 - 2g gives
            g = W(l, m, n) = ceil((l-2)(m+n-2)/4).

These are the face permutation of PROOF.md section 0 and checks (i)-(iii) of section 6,
plus connectivity and a mirror-image consistency check.

Command line:   python3 check.py FILE.json
FILE holds {"l": .., "m": .., "n": .., "rotation": {vertex: [neighbours]}}
(the output format of construct.py).  Prints a report, exits 1 on failure.
"""
import json
import sys
from collections import Counter


def white(l, m, n):
    """W(l,m,n) = ceil((l-2)(m+n-2)/4), in exact integer arithmetic."""
    return -((-(l - 2) * (m + n - 2)) // 4)


def parts_of(rot):
    """Parts of a complete multipartite graph: the part of v is the set of vertices
    NOT in the list of v.  Returns the list of parts, or raises ValueError."""
    V = set(rot)
    for v, L in rot.items():
        if len(set(L)) != len(L):
            raise ValueError("the list at %r repeats a neighbour" % (v,))
        if v in L:
            raise ValueError("loop at %r" % (v,))
        if not set(L) <= V:
            raise ValueError("the list at %r names an unknown vertex" % (v,))
    part = {v: frozenset(V - set(L)) for v, L in rot.items()}
    for v in V:
        for w in part[v]:
            if part[w] != part[v]:
                raise ValueError("non-adjacency is not an equivalence (%r, %r): "
                                 "not a complete multipartite graph" % (v, w))
    return sorted(set(part.values()), key=len)


def trace_faces(rot, step=+1):
    """Faces as lists of darts (u, v).  step=+1: leave v by the successor of u in rot[v];
    step=-1: by the predecessor (the mirror image, which must give the same face sizes)."""
    succ = {}
    for v, L in rot.items():
        d = len(L)
        for i, u in enumerate(L):
            succ[(v, u)] = L[(i + step) % d]
    seen, faces = set(), []
    for v, L in rot.items():
        for u in L:
            if (u, v) in seen:
                continue
            face, dart = [], (u, v)
            while dart not in seen:
                seen.add(dart)
                face.append(dart)
                a, b = dart
                dart = (b, succ[(b, a)])
            if dart != (u, v):
                raise ValueError("face tracing did not close up")
            faces.append(face)
    return faces


def connected(rot):
    start = next(iter(rot))
    seen, todo = {start}, [start]
    while todo:
        for w in rot[todo.pop()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(rot)


def genus_report(rot):
    """V, E, F, genus and face sizes of any connected rotation system."""
    for v, L in rot.items():
        for w in L:
            if v not in rot.get(w, ()):
                raise ValueError("edge %r-%r is listed at one end only" % (v, w))
    if not connected(rot):
        raise ValueError("graph is not connected")
    V = len(rot)
    E = sum(len(L) for L in rot.values()) // 2
    faces = trace_faces(rot, +1)
    mirror = trace_faces(rot, -1)
    if Counter(map(len, faces)) != Counter(map(len, mirror)):
        raise ValueError("face sizes differ from those of the mirror image")
    chi = V - E + len(faces)
    if chi % 2:
        raise ValueError("odd Euler characteristic")
    return {"V": V, "E": E, "F": len(faces), "genus": (2 - chi) // 2,
            "face_sizes": dict(sorted(Counter(map(len, faces)).items()))}


def check_multipartite(rot, sizes):
    """Is rot an embedding of the complete multipartite graph with these part sizes?
    Returns the report of genus_report plus "parts"; raises ValueError otherwise."""
    parts = parts_of(rot)
    if sorted(map(len, parts)) != sorted(sizes):
        raise ValueError("part sizes %s, expected %s" % (sorted(map(len, parts)), sorted(sizes)))
    rep = genus_report(rot)
    rep["parts"] = [sorted(p, key=str) for p in parts]
    return rep


def check_tripartite(rot, l, m, n):
    try:
        rep = check_multipartite(rot, (l, m, n))
    except ValueError as e:
        return {"ok": False, "error": str(e)}
    rep.pop("parts")
    rep["W"] = white(l, m, n)
    rep["ok"] = rep["genus"] == rep["W"] and rep["E"] == l * m + l * n + m * n
    if not rep["ok"]:
        rep["error"] = "genus %d, W = %d" % (rep["genus"], rep["W"])
    return rep


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    data = json.load(open(argv[1]))
    rep = check_tripartite(data["rotation"], data["l"], data["m"], data["n"])
    print("K_{%d,%d,%d}: %s" % (data["l"], data["m"], data["n"], json.dumps(rep)))
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
