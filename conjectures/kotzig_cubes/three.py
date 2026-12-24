"""K_40 minus K_16 into 55 three-dimensional cubes: finds them, checks them and writes Three.lean's tables.
Levels: 0', 1' (the hole, points 0-15) and 0, 1, 2 (points 16-39), each a copy of F_2^3."""
import random, itertools, sys
random.seed(1)
def indep(v):
    s = {0}
    for x in v:
        if x in s: return False
        s |= {x ^ y for y in s}
    return True
trip = [t for t in itertools.combinations(range(1, 8), 3) if indep(t)]
def part(S, shift):      # split S into independent triples after the shift
    S = sorted(S)
    if not S: return []
    for t in itertools.combinations(S[1:], 2):
        b = (S[0],) + t
        if indep([x ^ shift for x in b]):
            r = part([x for x in S if x not in b], shift)
            if r is not None: return [b] + r
    return None
def attempt():
    used = {}
    def use(p, q, u):
        k = (min(p, q), max(p, q)); s = used.setdefault(k, set())
        if u in s: return False
        s.add(u); return True
    blocks = []          # (levels by label, [(vector, label)])
    for x in (0, 1):
        for s in range(3):
            if s == x: continue
            y = (2 * x - s) % 3; X, S, C, Y = x, 2 + s, 2 + x, 2 + y
            t = list(random.choice(trip)); random.shuffle(t)
            for u in t[:2]:
                if not (use(X, S, u) and use(C, Y, u)): return
            if not (use(X, C, t[2]) and use(S, Y, t[2])): return
            blocks.append(([X, S, C, Y], [(t[0], 1), (t[1], 1), (t[2], 2)]))
    for p, q in ((2, 3), (2, 4), (3, 4)):
        t = list(random.choice(trip)); random.shuffle(t)
        for u in t[:2]:
            if not (use(p, p, u) and use(q, q, u)): return
        if not use(p, q, t[2]): return
        blocks.append(([p, q], [(t[0], 0), (t[1], 0), (t[2], 1)]))
    for q in range(2, 5):
        for p in range(q + 1):
            U = used[(p, q)]; w = min(U) if p != q else 0
            P = part([u for u in range(p == q, 8) if u not in U], w)
            if P is None: return
            for b in P: blocks.append(([p, q] if p != q else [p], [(u, int(p != q)) for u in b]))
    return blocks
while True:
    B = attempt()
    if B: break
cubes = []
for lab, b in B:
    seen = set()
    for l in range(len(lab)):
        for v in range(8):
            if (v, l) in seen: continue
            c = []
            for z in range(8):
                a, m = v, l
                for i in range(3):
                    if z >> i & 1: a ^= b[i][0]; m ^= b[i][1]
                seen.add((a, m)); c.append(a + 8 * lab[m])
            cubes.append(c)
loc = [[0] * 40 for _ in range(40)]; cnt = 0
for j, c in enumerate(cubes):
    assert len(set(c)) == 8
    for z in range(8):
        for i in range(3):
            u, v = c[z], c[z ^ 1 << i]
            assert max(u, v) >= 16 and loc[u][v] == 0
            loc[u][v] = 24 * j + 3 * z + i + 1; cnt += 1
assert cnt == 40 * 39 - 16 * 15 and len(cubes) == 55
def show(name, T, doc):
    out = f"/-- {doc} -/\ndef {name} : List (List ℕ) := [\n"
    for k, r in enumerate(T):
        line = "  [" + ", ".join(map(str, r)) + "]" + ("," if k + 1 < len(T) else "]")
        while len(line) > 100:
            c = line.rfind(",", 0, 99); out += line[:c + 1] + "\n"; line = "    " + line[c + 1:].strip()
        out += line + "\n"
    return out
print(show("cubes3", cubes, "The 55 cubes, each as the list of its 8 vertices."))
print(show("loc3", loc, "Where the edge `u v` is: `24 * cube + 3 * vertex + direction + 1`."))
