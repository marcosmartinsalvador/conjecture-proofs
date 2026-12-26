"""python3 verify_direct.py FILE.json ...: checks a direct large set on v = q + 2 points from the JSON alone.

Points: 0, ..., q - 1 (the field with q elements) and two more points q and q + 1, which every map below fixes.
File: q, and a list "base" of {class, times}: the class (v/3 triples) is multiplied by every number in "times".
Checked: the classes obtained form one Kirkman system (every class a partition, every pair of points once), and
its q translates x -> x + i contain every triple of points exactly once."""
import sys, json, itertools


def verify(fn):
    d = json.load(open(fn)); q = d["q"]; v = q + 2; seen = set(); system = []; classes = 0
    for b in d["base"]:
        for k in b["times"]:
            c = [tuple(x if x >= q else x * k % q for x in t) for t in b["class"]]
            assert sorted(x for t in c for x in t) == list(range(v)); classes += 1; system += c
    for t in system:
        for x, y in itertools.combinations(sorted(t), 2):
            assert (x, y) not in seen; seen.add((x, y))
    assert len(seen) == v * (v - 1) // 2 and classes == (v - 1) // 2
    # a translate is told apart by the triple moved so that its smallest field element becomes 0
    # so it is enough that the triples of the one system lie in different orbits of the translations
    orbits = set()
    for t in system:
        f = [x for x in t if x < q]; e = tuple(sorted(x for x in t if x >= q))
        orbits.add((min(tuple(sorted((x - a) % q for x in f)) for a in f), e))
    assert len(orbits) == len(system) and len(system) * q == v * (v - 1) * (v - 2) // 6
    # no triple may be fixed by a translation: a orbit is then of full size q
    assert q % 3 != 0 and all(q % p for p in range(2, int(q ** 0.5) + 1))
    return f"OK large set on {v} points: {q} systems, {len(system) * q} triples, each once"


if __name__ == "__main__":
    for f in sys.argv[1:]:
        print(f, verify(f), flush=True)
