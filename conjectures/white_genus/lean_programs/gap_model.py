#!/usr/bin/env python3
"""The system of PROOF.md section 3 (m = n + 2) in the form used by the Lean files
TransVar.lean, GapData.lean, GapCyc.lean, GapCert.lean (see LEAN_NOTES.md).

m = 2h + 3, h >= 4, n = 2h + 1. The Lean files describe the system as a translated system
whose marks sit at an "effective position" (a kind) that depends on the residue where the
step starts. This script builds the system from the natural-number formulas of GapData.lean
(same names) and checks, for m = 11, ..., 41:

  * it is exactly the system of rotations.base(m, m - 2): same rows, same pairing;
  * the three properties the general theory needs (each word is a permutation, the steps of
    a kind and of its position agree, every row has every kind once);
  * the formula gapGn of GapCyc.lean for the rows around a residue, one cycle around every
    residue other than 2, two cycles around 2 with the class gapInA;
  * the facts of GapCert.lean: the pattern of the rows 0 and 1, and the rows 0 and 7.

Run: python3 gap_model.py
"""
import rotations as RT

WORDS = ["31204", "14203", "13204", "14203", "42301", "12304", "43102", "31204", "41203"]
def gapD(w, s): return int(WORDS[w][s]) if w < 9 and s < 5 else 0
def gapE(w, d): return WORDS[w].index(str(d)) if w < 9 and d < 5 else 0
def gapPn(h, x): return x if x <= h else 3 * h + 3 - x
def gapMun(h, e): return h + 1 if e == 1 else (1 if e == h + 1 else e)
def gapBare(h, e): return e == 1 or e == h + 1
def gapCn(h, e): return 0 if e == 0 else (e - 1 if e <= h else e - 2)
def gapMposn(h, c): return 0 if c == 0 else (c + 1 if c <= h - 1 else c + 2)
def gapWn(h, x):
    j = 3 - x if x <= 3 else 2 * h + 6 - x
    return j if j < 7 else (7 if j % 2 == 1 else 8)
def gapEffn(h, x, i):
    return h + 1 + gapD(gapWn(h, x), i - (h + 1)) if h + 1 <= i <= h + 5 else i
def gapEffinvn(h, x, e):
    return h + 1 + gapE(gapWn(h, x), e - (h + 1)) if h + 1 <= e <= h + 5 else e
def gapGn(h, b, i):
    if i == 2: return h + 4
    if i == h + 5: return 1
    if i in (h + 2, h + 3, h + 4, h + 6):
        b1 = 0 if b == 2 * h + 2 else b + 1
        return h + 1 + gapE(gapWn(h, b), gapD(gapWn(h, b1), i - (h + 2)))
    return 2 * h + 2 if i == 0 else i - 1
def gapInA(h, i): return (2 <= i <= h + 1) or i == h + 3 or i == h + 4

def cycles_of(perm):
    seen, out = set(), []
    for x in perm:
        if x in seen: continue
        c = []
        while x not in seen:
            seen.add(x); c.append(x); x = perm[x]
        out.append(c)
    return out

def to_sys(rows, pairs):
    """The paper's rows and paired steps as maps a[r][u] (next symbol in row r) and
    mate[r][v] (next row around the symbol v)."""
    l = len(rows); s = len(rows[0])
    a = [dict() for _ in range(l)]; mate = [dict() for _ in range(l)]
    for r, row in enumerate(rows):
        for u, v in RT.arcs(row): a[r][u] = v
    for (r, u, v), (t, b, aa) in pairs:
        assert (u, v) == (aa, b) and a[r][u] == v and a[t][v] == u
        assert v not in mate[r] and u not in mate[t]
        mate[r][v] = t; mate[t][u] = r
    for r in range(l): assert len(mate[r]) == s
    return a, mate

def build(h):
    """TransVar.sys for the data of GapData.lean; symbols: residues 0..m-1, marks m..m+n-1."""
    m = 2 * h + 3; n = m - 2
    P = [gapPn(h, x) for x in range(m)]
    assert sorted(P) == list(range(m)) and all(gapPn(h, gapPn(h, x)) == x for x in range(m))
    d = lambda i: (P[(i + 1) % m] - P[i % m]) % m
    for x in range(m):
        for i in range(m):
            assert gapEffinvn(h, x, gapEffn(h, x, i)) == i
            assert gapEffn(h, x, gapEffinvn(h, x, i)) == i
            assert d(gapEffn(h, x, i)) == d(i)
    rowinv = {}
    for r in range(m):
        kinds = [gapEffn(h, (P[i] + r) % m, i) for i in range(m)]
        assert sorted(kinds) == list(range(m)), ('row', h, r)
        for i, e in enumerate(kinds): rowinv[r, e] = i
    a = [dict() for _ in range(m)]; mate = [dict() for _ in range(m)]
    for r in range(m):
        for b in range(m):
            i = gapPn(h, (b - r) % m)
            e = gapEffn(h, b, i)
            a[r][b] = (m + gapCn(h, e)) if not gapBare(h, e) else (P[(i + 1) % m] + r) % m
            u = (P[(i - 1) % m] + r) % m
            j = gapEffinvn(h, b, gapMun(h, gapEffn(h, u, (i - 1) % m)))
            mate[r][b] = (b - P[j]) % m
        for c in range(n):
            e = gapMposn(h, c)
            i = rowinv[r, e]
            a[r][m + c] = (P[(i + 1) % m] + r) % m
            w = (P[i] + r - d(e)) % m
            mate[r][m + c] = (w - P[gapEffinvn(h, w, e)]) % m
    return m, n, P, a, mate

def check(h):
    m, n, P, a, mate = build(h)
    rows, pairs = RT.base(m, n)
    a0, mate0 = to_sys(rows, pairs)
    assert a == a0 and mate == mate0, ('differs from rotations.base', m)
    for r in range(m):
        assert len(cycles_of(a[r])) == 1
        for v in a[r]:
            t = mate[r][v]; w = a[t][v]
            assert mate[t][w] == r and a[r][w] == v, ('quad', r, v)
    for v in a[0]:
        cs = cycles_of({r: mate[r][v] for r in range(m)})
        assert len(cs) == (2 if v == 2 else 1), (m, v)
    for b in range(m):
        for i in range(m):
            assert mate[(b - P[i]) % m][b] == (b - P[gapGn(h, b, i)]) % m
    assert all(gapInA(h, gapGn(h, 2, i)) == gapInA(h, i) for i in range(m))
    cs = cycles_of({i: gapGn(h, 2, i) for i in range(m)})
    cA = [c for c in cs if 2 in c][0]; cB = [c for c in cs if 1 in c][0]
    assert sorted(cA) == [i for i in range(m) if gapInA(h, i)] and (h + 5) in cB
    z = m + 2 * h; c0 = m
    assert a[0][z] == 0 and a[0][0] == c0 and a[0][c0] == 1 and a[0][1] == 2
    assert a[1][z] == 1 and a[1][1] == c0 and a[1][c0] == 2
    assert (2 - P[2]) % m == 0 and (2 - P[1]) % m == 1 and (2 - P[h + 5]) % m == 7
    for r in (0, 7):
        assert a[mate[r][2]][2] < m

if __name__ == '__main__':
    for h in range(4, 20):
        check(h)
    print('section 3 system in the Lean form: all checks passed for m = 11, ..., 41')
