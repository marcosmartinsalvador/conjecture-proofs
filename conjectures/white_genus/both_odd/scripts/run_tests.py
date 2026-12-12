#!/usr/bin/env python3
"""Runs every check of the statements of ../PROOF.md and prints a report ending with one
summary line.  T8 compares objects typed in by hand from PROOF.md with construct.py.
Exit status 0 iff everything passed.

    python3 run_tests.py              default range, max m = 51 (about 70 seconds)
    python3 run_tests.py --max-m 71   larger range
"""
import argparse
import random
import sys
import time
from itertools import product

import check
import construct as K

RESULTS = []


def test(label):
    def deco(f):
        def run(*args):
            t0 = time.time()
            fails, count = [], [0]

            def expect(cond, *what):
                count[0] += 1
                if not cond:
                    fails.append(what)
            try:
                f(expect, *args)
            except Exception as e:               # e.g. an assertion inside the construction
                fails.append(("raised", type(e).__name__, str(e)[:200]))
            RESULTS.append((label, count[0], fails))
            print("%s  %-68s %6d checks  %5.1fs" % ("PASS" if not fails else "FAIL", label,
                                                    count[0], time.time() - t0), flush=True)
            for x in fails[:10]:
                print("      failure:", x)
        return run
    return deco


def odd_pairs(lo, hi):
    return [(m, n) for m in range(lo, hi + 1, 2) for n in range(3, m + 1, 2)]


def inv_link(rows, pair, b):
    """Inverse link at symbol b, from the definition: from the visit of b in row r take the
    outgoing step and go to the row of its reverse."""
    out = {}
    for r, L in rows.items():
        i = L.index(b)
        out[r] = pair[(r, b, L[(i + 1) % len(L)])][0]
    return out


def n_cycles(perm):
    return len(K.cycles(perm))


def same_cycle(perm, x, y):
    return any(x in c and y in c for c in K.cycles(perm))


def is_pairing(rows, pair):
    st = {(r, L[i], L[(i + 1) % len(L)]) for r, L in rows.items() for i in range(len(L))}
    return set(pair) == st and all(pair[b] == a and b != a and (a[1], a[2]) == (b[2], b[1])
                                   for a, b in pair.items())


# --------------------------------------------------------------------------- T1

@test("T1 Theorem: embedding(l,m,n) has genus W, odd n <= m <= M, l = m..m+5")
def t1(expect, M):
    for (m, n), l in product(odd_pairs(3, M), range(6)):
        rep = check.check_tripartite(K.embedding(m + l, m, n), m + l, m, n)
        expect(rep["ok"], (m + l, m, n), rep.get("error"))


@test("T1 Theorem: random larger cases")
def t1_random(expect, M):
    rng = random.Random(2026)
    for _ in range(8):
        m = rng.randrange(M + 2, M + 22, 2)
        n = rng.randrange(3, m + 1, 2)
        l = m + rng.randrange(0, 12)
        rep = check.check_tripartite(K.embedding(l, m, n), l, m, n)
        expect(rep["ok"], (l, m, n), rep.get("error"))


# --------------------------------------------------------------------------- T2

def system_checks(expect, rows, pair, B, C, m, n):
    syms = set(B) | set(C)
    expect(len(B) == m and len(C) == n and len(rows) == m, "sizes", m, n)
    for r, L in rows.items():
        expect(len(L) == len(syms) and set(L) == syms, "row not a permutation", m, n, r)
    expect(is_pairing(rows, pair), "not a pairing", m, n)
    sq = K.bc_squares(pair, B, C)
    for b, c in product(B, C):
        expect(len(sq.get((b, c), ())) == 1, "bc square", m, n, b, c)
    for c in C:
        expect(n_cycles(inv_link(rows, pair, c)) == 1, "mark link", m, n, c)


@test("T2 sec. 2 rules 1-2: rows, pairing, admissible; Lemma 2.1 (marks)")
def t2_basic(expect, M):
    for m, n in odd_pairs(3, M):
        if m - n != 2:
            for sw in (False, True):
                rows, pair, B, C, _ = K.translated_system(m, n, switch=sw)
                system_checks(expect, rows, pair, B, C, m, n)


@test("T2 Lemmas 2.2, 2.3: psi on positions, cycles before the switch")
def t2_positions(expect, M):
    for m, n in odd_pairs(3, M):
        if m - n == 2:
            continue
        rows, pair, B, C, meta = K.translated_system(m, n, switch=False)
        h, k, P, bare = meta["h"], meta["k"], meta["P"], sorted(meta["bare"])
        for b in B:
            inv = inv_link(rows, pair, b)
            row_at = {i: (b - P[i]) % m for i in range(m)}          # visit at position i
            pos_of = {r: i for i, r in row_at.items()}
            img = {i: pos_of[inv[row_at[i]]] for i in range(m)}
            # marked i -> i+1; bare j -> h+j+1; bare h+j -> j+1 (cyclically)
            want = {i: (i + 1) % m for i in range(m)}
            for j in range(1, k + 1):
                want[j], want[h + j] = (h + j + 1) % m, (j + 1) % m
            expect(img == want, "position rule", m, n, b)
            if k > 0:      # suppressing marked positions: x -> x + k + 1 (mod 2k) on indices
                first = {}
                for x, p in enumerate(bare):
                    q = img[p]
                    while q not in meta["bare"]:
                        q = img[q]
                    first[x] = bare.index(q)
                expect(all(first[x] == (x + k + 1) % (2 * k) for x in first), "j -> j+k+1", m, n, b)
            ncyc = n_cycles(inv)
            expect(ncyc == (1 if k % 2 == 0 else 2), "cycles at residue", m, n, b, ncyc)
            if k % 2 == 1:     # the two cycles are told apart by the parity of the index
                cyc_of = {r: i for i, c in enumerate(K.cycles(inv)) for r in c}
                par = {x % 2: set() for x in range(2)}
                for x, p in enumerate(bare):
                    par[x % 2].add(cyc_of[row_at[p]])
                expect(len(par[0]) == len(par[1]) == 1 and par[0] != par[1], "parity", m, n, b)


def split_at_two(expect, rows, pair, B, m, n):
    """Single links at every residue except 2, where rows 0 and 1 lie in different cycles."""
    for b in B:
        inv = inv_link(rows, pair, b)
        if b == 2:
            expect(n_cycles(inv) == 2 and not same_cycle(inv, 0, 1), "residue 2", m, n)
        else:
            expect(n_cycles(inv) == 1, "residue not single", m, n, b)


def pattern_XY(expect, rows, m, n):
    """X = (7,0,1,2,3,[4],5,6), Y = (7,2,1,3,...), with |[4]| = s-7 = 1 mod 4."""
    loc = K.odd_k_locals(rows, m)
    X, Y = rows[0], rows[1]
    X = X[X.index(loc[7]):] + X[:X.index(loc[7])]
    Y = Y[Y.index(loc[7]):] + Y[:Y.index(loc[7])]
    expect(X[:5] == [loc[i] for i in (7, 0, 1, 2, 3)] and Y[:4] == [loc[i] for i in (7, 2, 1, 3)],
           "X, Y pattern", m, n)
    expect(len(X) - 7 == m + n - 7 and (m + n - 7) % 4 == 1, "bracket length", m, n)


@test("T2 Lemma 2.4, sec. 3 summary, sec. 4: only residue 2 split; X, Y")
def t2_switch(expect, M):
    for m, n in odd_pairs(3, M):
        k = (m - n) // 2
        if k % 2 == 1 and (k > 1 or m >= 11):
            rows, pair, B, C, _ = K.l_eq_m_system(m, n)
            split_at_two(expect, rows, pair, B, m, n)
            pattern_XY(expect, rows, m, n)


@test("T2 Lemmas 1, A, B at l = m: F = ms/2 + mn (- 1 if k odd), genus W")
def t2_lm(expect, M):
    for m, n in odd_pairs(3, M):
        k = (m - n) // 2
        if k == 1 and m < 11:
            continue
        rows, pair, B, C, _ = K.l_eq_m_system(m, n)
        rep = check.check_tripartite(K.rotation_from_pairing(rows, pair, B, C), m, m, n)
        F = m * (m + n) // 2 + m * n - (k % 2)
        expect(rep["ok"] and rep["F"] == F, (m, n), rep.get("F"), F)


# --------------------------------------------------------------------------- T3

STRINGS = "12304 13204 14302 31204 34201 41203 42103".split()
TABLE = {("12304", "43102"): "(05)(1342)", ("13204", "14203"): "(015)(234)",
         ("14203", "13204"): "(015)(234)", ("14203", "42301"): "(025)(134)",
         ("31204", "14203"): "(023415)", ("31204", "41203"): "(05)(1234)",
         ("41203", "31204"): "(05)(1234)", ("42301", "12304"): "(05)(1234)",
         ("43102", "31204"): "(025)(134)"}


def model(x, y):
    """i -> 1 + x^{-1}(y[i]) (0 <= i < 5), 5 -> 0."""
    perm = {i: 1 + x.index(y[i]) for i in range(5)}
    perm[5] = 0
    return perm


def fmt(perm):
    cs = [c[c.index(min(c)):] + c[:c.index(min(c))] for c in K.cycles(perm)]
    return "".join("(" + "".join(map(str, c)) + ")" for c in sorted(cs))


@test("T3 Lemma 3.1 and the table of nine pairs (sec. 3)")
def t3(expect, M):
    for (x, y), c in TABLE.items():
        expect(fmt(model(x, y)) == c, "table entry", x, y, fmt(model(x, y)), c)
    for m in range(11, max(M, 61) + 1, 2):
        T = K.T_word(m)
        expect(len(T) == m and all(sorted(w) == list("01234") and w[3] == "0" for w in T), "word", m)
        strs = {"".join(T[(j + i) % m][i] for i in range(5)) for j in range(m)}
        expect(strs == set(STRINGS), "row strings", m, sorted(strs))
        expect({(T[j], T[(j + 1) % m]) for j in range(m)} == set(TABLE), "consecutive pairs", m)
        single = [u for u in range(m) if n_cycles(model(T[(2 - u) % m], T[(3 - u) % m])) == 1]
        expect(single == [2], "only u = 2 single before the swap", m, single)


@test("T3 sec. 3 links at residues: true first-return map = tau_u")
def t3_model(expect, M):
    for m in range(11, M + 1, 2):
        rows, pair, B, C, meta = K.narrow_gap_system(m)
        T, h, P = meta["T"], meta["h"], meta["P"]
        system_checks(expect, rows, pair, B, C, m, m - 2)
        for u in B:
            inv = inv_link(rows, pair, u)
            row_at = {i: (u - P[i]) % m for i in range(m)}
            pos_of = {r: i for i, r in row_at.items()}
            keep = {h + 1 + i: i for i in range(5)}
            keep[(h + 6) % m] = 5                   # the run after the slots, through position 1
            act = {}
            for p, i in keep.items():               # first return to the kept positions
                q = pos_of[inv[row_at[p]]]
                while q not in keep:
                    q = pos_of[inv[row_at[q]]]
                act[i] = keep[q]
            want = model(T[(2 - u) % m], T[(3 - u) % m])
            want[3], want[5] = want[5], want[3]
            expect(act == want, "compressed link", m, u)


# --------------------------------------------------------------------------- T4

def follow(new_rows, pair, tags, start_row, x):
    """From the visit of x in start_row follow the inverse link through new pairs until an
    old outgoing step; return (rows visited, old owner, that step)."""
    path, r = [], start_row
    while True:
        path.append(r)
        L = new_rows[r]
        w = L[(L.index(x) + 1) % len(L)]
        t = tags.get((r, x, w), ("old", r))
        if t[0] == "old":
            return path, t[1], (x, w)
        r = pair[(r, x, w)][0]
        assert len(path) < 6


def new_home(tags, O, u, x):
    """Row that now holds the old step u -> x of old row O."""
    hits = [k[0] for k, t in tags.items() if t == ("old", O) and k[1:] == (u, x)]
    return hits[0] if hits else O


LINK_TABLE = {0: ("WX X", None), 1: ("XY X", "W Y"), 2: ("Y X", "XW Y"), 3: ("Y Y", "WX X"),
              4: ("XW X", None), 5: ("WX X", None), 6: ("XW X", None), 7: ("W X", "YX Y")}


@test("T4 sec. 5 new rows, relocation, chains (one-letter [4])")
def t4_tables(expect, M):
    loc = {i: i for i in (0, 1, 2, 3, 5, 6, 7)}
    old = {"X": [7, 0, 1, 2, 3, 4, 5, 6], "Y": [7, 2, 1, 3, "rest"]}
    new, pair, tags = K.add_row_odd(old, None, "X", "Y", "W", loc)
    expect(new["X"] == [0, 1, 7, 2, 5, 6, 3, 4] and new["W"] == [7, 0, 4, 5, 2, 1, 3, 6]
           and new["Y"] == [7, 1, 2, 3, "rest"], "new rows", new)
    for row, sts, dest in (("X", "70 01 12 23 34 45 56 67", "WXYYXWXW"), ("Y", "72 21 13", "XWW")):
        for st, d in zip(sts.split(), dest):
            expect(tags.get((d, int(st[0]), int(st[1]))) == ("old", row), "step table", row, st, d)
    newpairs = sorted(tuple(sorted((a[1], a[2]))) for a in pair)
    expect(newpairs == sorted([(0, 4), (0, 4), (1, 7), (1, 7), (2, 5), (2, 5), (3, 6), (3, 6)]),
           "new pairs 04/40 17/71 25/52 36/63", newpairs)
    for x, (fx, fy) in LINK_TABLE.items():
        for O, want in (("X", fx), ("Y", fy)):
            if want is None:
                continue
            L = old[O]
            u = L[L.index(x) - 1]
            path, owner, _ = follow(new, pair, tags, new_home(tags, O, u, x), x)
            got = "".join(path) + " " + owner
            expect(got == want, "link-path table", x, O, got, want)


@test("T4 Expansion Lemma: chains cross both rows, beta = id")
def t4_expand(expect, M):
    for L in range(1, 4 * M, 4):
        letters = ["l%d" % i for i in range(L)]
        old = {"I": ["z"] + letters}
        new, pair, tags = K.add_row_even(old, None, "I", 0, "J")
        expect(sorted(new["I"]) == sorted(new["J"]) == sorted(old["I"]), "copies", L)
        if L == 5:
            expect(new["I"][-1] == "l2", "the pair with z is now at c", new["I"])
        for i, x in enumerate(["z"] + letters):
            prev, nxt = old["I"][i - 1], old["I"][(i + 1) % (L + 1)]
            path, owner, st = follow(new, pair, tags, new_home(tags, "I", prev, x), x)
            expect(sorted(path) == ["I", "J"] and st == (x, nxt), "path", L, x, path, st)
            if L == 5:
                want = {"z": "JI", "l0": "IJ", "l1": "JI", "l2": "IJ", "l3": "JI", "l4": "IJ"}[x]
                expect("".join(path) == want, "IJ,JI,IJ,JI,IJ", x, path)


@test("T4 Lemma D on the real systems: admissible, single links, genus W")
def t4_real(expect, M):
    for m, n in odd_pairs(3, M):
        k = (m - n) // 2
        if k == 1 and m < 11:
            continue
        rows, pair, B, C, _ = K.l_eq_m_system(m, n)
        if k % 2:
            variants = [K.add_row_odd(rows, pair, 0, 1, "W", K.odd_k_locals(rows, m))]
        else:
            zs = range(len(rows[0])) if m <= 15 else [0]
            variants = [K.add_row_even(rows, pair, 0, z, "W") for z in zs]
        for new, npair, tags in variants:
            expect(is_pairing(new, npair), "pairing", m, n)
            home = {}
            for st in K.steps(new):
                t = tags.get(st, ("old", st[0]))
                if t[0] == "old":
                    home[(t[1], st[1], st[2])] = st
            expect(all(npair[home[a]] == home[b] for a, b in pair.items()), "old pair lost", m, n)
            for v in list(B) + list(C):
                expect(n_cycles(inv_link(new, npair, v)) == 1, "link not single", m, n, v)
            sq = K.bc_squares(npair, B, C)
            expect(all((b, c) in sq for b, c in product(B, C)), "bc lost", m, n)
            rep = check.check_tripartite(K.rotation_from_pairing(new, npair, B, C), m + 1, m, n)
            expect(rep["ok"] and rep["F"] == (m + 1) * (m + n) // 2 + m * n, (m + 1, m, n), rep.get("error"))


# --------------------------------------------------------------------------- T5

SMALL = {(5, 5): (13, 55, 34, 5), (6, 5): (14, 63, 39, 6), (7, 7): (19, 119, 76, 13),
         (8, 7): (20, 131, 83, 15), (9, 9): (25, 207, 134, 25), (10, 9): (26, 223, 143, 28)}


@test("T5 sec. 6: the six small maps (data), V, E, F, g")
def t5(expect, M):
    for (l, m), want in SMALL.items():
        rep = check.check_tripartite(K.small_case(l, m), l, m, m - 2)
        expect(rep["ok"] and (rep["V"], rep["E"], rep["F"], rep["genus"]) == want, (l, m), rep)


# --------------------------------------------------------------------------- T6

@test("T6 (F2) values: quadrangular K_{3,s} (s = 2 mod 4), K_{4,s}")
def t6_quad(expect, M):
    for s in range(2, 4 * M, 2):
        for a, rot, ok in ((3, K.quad_K3(s) if s % 4 == 2 else None, s % 4 == 2), (4, K.quad_K4(s), True)):
            if ok:
                rep = check.check_multipartite(rot, (a, s))
                expect(rep["face_sizes"] == {4: a * s // 2} and rep["genus"] == (a - 2) * (s - 2) // 4,
                       (a, s), rep["face_sizes"], rep["genus"])


@test("T6 (F3), Lemmas 7.1, 7.2: sums add (s-2)/2 and (s-2)/4")
def t6_sum(expect, M):
    for m, n in odd_pairs(3, M):
        s = m + n
        for l in (m, m + 1):
            rot = K.base_embedding(l, m, n)
            g0 = check.check_tripartite(rot, l, m, n)["genus"]
            row = sorted(v for v in rot if v[0] == "a")[0]
            sums = [(2, K.quad_K4(s))] + ([(1, K.quad_K3(s))] if s % 4 == 2 else [])
            for add, aux in sums:
                new = K.diamond_sum(rot, row, aux, "R1", lambda v: "a_" + str(v))
                rep = check.check_multipartite(new, (l + add, m, n))
                expect(rep["genus"] - g0 == add * (s - 2) // 4, (l, m, n, add), rep["genus"], g0)


# --------------------------------------------------------------------------- T7

@test("T7 negative controls for check.py")
def t7(expect, M):
    rng = random.Random(7)
    changed = 0
    for (l, m, n) in [(5, 5, 3), (7, 7, 3), (8, 7, 5), (11, 11, 9), (13, 11, 7), (15, 15, 3)]:
        good = K.embedding(l, m, n)
        expect(check.check_tripartite(good, l, m, n)["ok"], "control", l, m, n)
        expect(not check.check_tripartite(good, l + 1, m, n)["ok"], "wrong l accepted", l, m, n)
        for _ in range(20):
            bad = {v: list(L) for v, L in good.items()}
            v = rng.choice(sorted(bad))
            w = rng.choice(bad[v])
            kind = rng.randrange(4)
            if kind == 0:                      # drop an edge at both ends
                bad[v].remove(w); bad[w].remove(v)
            elif kind == 1:                    # drop it at one end only
                bad[v].remove(w)
            elif kind == 2:                    # list a neighbour twice
                bad[v].append(w)
            else:                              # add an edge inside a part
                x = next(u for u in sorted(bad) if u != v and u[0] == v[0])
                bad[v].append(x); bad[x].append(v)
            expect(not check.check_tripartite(bad, l, m, n)["ok"], "corruption accepted", kind)
        for _ in range(40):                    # swap two neighbours: still K_{l,m,n}
            bad = {v: list(L) for v, L in good.items()}
            v = rng.choice(sorted(bad))
            i, j = rng.sample(range(len(bad[v])), 2)
            bad[v][i], bad[v][j] = bad[v][j], bad[v][i]
            rep = check.check_tripartite(bad, l, m, n)
            expect("genus" in rep and rep["genus"] >= rep["W"], "below the lower bound", rep)
            expect(rep["ok"] == (rep["genus"] == rep["W"]), "verdict inconsistent", rep)
            changed += rep["genus"] != rep["W"]
    expect(changed > 0, "no swap changed the genus")
    print("      (%d of 240 swaps raised the genus and were reported)" % changed)


# --------------------------------------------------------------------------- T8
# Objects typed in by hand exactly as printed in PROOF.md, compared with construct.py.

ELEVEN = "31204 41203 31204 41203 34201 13204 14302 12304 42103 13204 41203".split()  # proof of Lemma 3.1
TAU2 = "(023)(154)"                                                                   # section 3, u = 2


def succ_map(L):
    return dict(zip(L, L[1:] + L[:1]))


@test("T8 printed objects, secs. 1-3: K_{4,s} remark, rules, switch, windows")
def t8_s123(expect, M):
    for s in range(4, 4 * M, 2):          # Remark after Lemma B: U1, U2 forward, D1, D2 backward
        rows = {"U1": list(range(s)), "U2": list(range(s)),
                "D1": list(range(s - 1, -1, -1)), "D2": list(range(s - 1, -1, -1))}
        pair = {}
        for j in range(s):
            for U, D in ((("U1", "D1"), ("U2", "D2")) if j % 2 == 0 else (("U1", "D2"), ("U2", "D1"))):
                a, b = (U, j, (j + 1) % s), (D, (j + 1) % s, j)
                pair[a], pair[b] = b, a
        lk = K.links(rows, pair, range(s))
        even = {"D1": "U1", "U1": "D2", "D2": "U2", "U2": "D1"}
        odd = {"D1": "U2", "U2": "D2", "D2": "U1", "U1": "D1"}
        expect(all(lk[w] == (even if w % 2 == 0 else odd) for w in range(s)), "K4 remark: links", s)
        rot = K.rotation_from_pairing(rows, pair)
        rep = check.check_multipartite(rot, (4, s))
        expect(rep["face_sizes"] == {4: 2 * s} and rep["genus"] == (s - 2) // 2, "K4 remark: faces", s)
        ren = {"R0": ("A", "D1"), "R1": ("A", "U1"), "R2": ("A", "D2"), "R3": ("A", "U2")}
        q = {ren.get(v, v): [ren.get(w, w) for w in L] for v, L in K.quad_K4(s).items()}
        expect(all(succ_map(q[v]) == succ_map(rot[v]) for v in rot), "quad_K4 is the remark's map", s)
    for m, n in odd_pairs(3, M):
        k, h = (m - n) // 2, (m - 1) // 2
        if k == 1:
            continue
        P = list(range(h + 1)) + list(range(m - 1, h, -1))              # P_h, section 2
        expect(K.P_list(m, h) == P and all(P[p] == (p if p <= h else m + h - p) for p in range(m)), "P_h", m)
        rows, pair, B, C, meta = K.translated_system(m, n, switch=False)
        expect(meta["bare"] == set(range(1, k + 1)) | set(range(h + 1, h + k + 1)), "bare positions", m, n)
        d = {p: (P[(p + 1) % m] - P[p]) % m for p in range(m)}
        for p in [p for p in range(m) if p not in meta["bare"]]:
            for b in B:   # rule 1: (b -> c_p) in row b - P[p] with (c_p -> b) in row b - P[p+1]
                expect(pair[((b - P[p]) % m, b, ("c", p))] == ((b - P[(p + 1) % m]) % m, ("c", p), b), "rule 1", m, p)
            lk = K.links(rows, pair, [("c", p)])[("c", p)]               # Lemma 2.1: r -> r - d_p
            expect(all(lk[r] == (r - d[p]) % m for r in range(m)), "Lemma 2.1", m, n, p)
        for j in range(1, k + 1):                                         # rule 2
            for b in B:
                expect(pair[((b - j) % m, b, (b + 1) % m)] == ((b + 1 + j) % m, (b + 1) % m, b), "rule 2", m, j)
        if k % 2 == 1:     # Lemma 2.3: positions 1, 2 and h+1, h+2 in different cycles
            for b in B:
                inv = inv_link(rows, pair, b)
                at = lambda p: (b - P[p]) % m
                expect(not same_cycle(inv, at(1), at(2)) and not same_cycle(inv, at(h + 1), at(h + 2)),
                       "Lemma 2.3", m, n, b)
            sw = K.translated_system(m, n)[1]
            edges = [(b, b + 1) for b in range(3, m - 1, 2)] + [(0, 1)]
            for b, b1 in edges:          # switch: row b-1 with row b+3, row b-2 with row b+2
                expect(sw[((b - 1) % m, b, b1)][0] == (b + 3) % m and sw[((b - 2) % m, b, b1)][0] == (b + 2) % m,
                       "switch", m, b)
            changed = {frozenset(st[1:]) for st in pair if sw[st] != pair[st]}
            expect(changed == {frozenset(e) for e in edges}, "switch only on the matched edges", m, n)
    for m in range(11, max(M, 61) + 1, 2):
        T = K.T_word(m)
        win = lambda j: "".join(T[(j + i) % m][i] for i in range(5))
        expect([win(j) for j in list(range(m - 4, m)) + list(range(7))] == ELEVEN, "eleven windows", m)
        expect(all(win(j) == T[j] for j in range(7, m - 4)), "tail windows equal T_j", m)
    sig = model("31204", "14203")
    tau = dict(sig)
    tau[3], tau[5] = sig[5], sig[3]
    expect(fmt(sig) == "(023415)" and fmt(tau) == TAU2, "tau_2", fmt(tau))


VISITS = """X 0 z0 new | 01 X;X 1 01 X | 17 new;X 7 17 new | 72 Y;X 2 72 Y | 25 new;X 5 25 new | 56 X;
X 6 56 X | 63 new;X 3 63 new | 3a X;Y 7 r7 Y | 71 new;Y 1 71 new | 12 X;Y 2 12 X | 23 X;Y 3 23 X | 3R Y;
W 7 67 X | 70 X;W 0 70 X | 0z new;W 5 l5 X | 52 new;W 2 52 new | 21 Y;W 1 21 Y | 13 Y;W 3 13 Y | 36 new;
W 6 36 new | 67 X"""      # proof of Lemma D (z = zeta, a = a1, l = aL, R / r = first / last of R)
CHAINS = {0: ("WX X", None), 1: ("XY X", "W Y"), 2: ("Y X", "XW Y"), 3: ("Y Y", "WX X"),
          5: ("WX X", None), 6: ("XW X", None), 7: ("W X", "YX Y")}     # proof of Lemma D
RELOC_X = dict(zip("7->0 0->1 1->2 2->3 3->a1 aL->5 5->6 6->7".split(), "W X Y Y X W X W".split()))
RELOC_Y = dict(zip("7->2 2->1 1->3".split(), "X W W".split()))


def printed_orderings(A):
    """Section 5: in I: a1 a4 A'_I a2 a3; in J: a3 a4 a1 a2 A'_J."""
    if len(A) == 1:
        return list(A), list(A)
    I2, J2 = printed_orderings(A[4:])
    return [A[0], A[3]] + I2 + [A[1], A[2]], [A[2], A[3], A[0], A[1]] + J2


@test("T8 printed objects, secs. 4-6: X, Y, A_I, A_J, new rows, tables")
def t8_s456(expect, M):
    for L in range(1, 4 * M, 4):
        A = ["a%d" % i for i in range(1, L + 1)]
        I, J, tI, tJ = K.expand(A)
        expect((I, J) == printed_orderings(A), "A_I, A_J", L)
        expect(I[-1] == J[0] == (A[2] if L >= 5 else A[0]), "zeta(A)", L)
        if L >= 5:
            expect(["J" if (u, v) in tJ else "I" for u, v in zip(A[:4], A[1:5])] == list("JIJI"), "old steps", L)
            zA = printed_orderings(A[4:])[0][-1]
            expect(tI[(A[0], A[3])] == tJ[(A[3], A[0])] and tI[(zA, A[1])] == tJ[(A[1], zA)], "new pairs", L)
    for m, n in odd_pairs(9, M):
        k = (m - n) // 2
        if k % 2 == 0 or (k == 1 and m < 11):
            continue
        rows, pair, B, C, _ = K.l_eq_m_system(m, n)
        c0, c1 = ("c", 0), ("c", m - 1)
        expect(rows[0][:4] == [0, c0, 1, 2] and rows[0][-1] == c1 and rows[1][:4] == [1, c0, 2, 3]
               and rows[1][-1] == c1, "section 4: rows 0 and 1", m, n)
        loc = K.odd_k_locals(rows, m)
        expect((loc[0], loc[1], loc[2], loc[3], loc[7]) == (0, c0, 1, 2, c1), "local names", m, n)
        A, R = rows[0][4:-3], rows[1][3:-1]    # X = 0 1 2 3 [4] 5 6 7, Y = 2 1 3 R 7 from local 0 / 2
        new, npair, tags = K.add_row_odd(rows, pair, 0, 1, "W", loc)
        I_, J_ = printed_orderings(A)
        ln = {**{str(i): loc[i] for i in loc}, "z": I_[-1], "a": A[0], "l": A[-1], "R": R[0], "r": R[-1]}
        dig = lambda w: [ln[ch] for ch in w]
        expect(new[0] == dig("0172563") + I_ and new[1] == dig("7123") + R
               and new["W"] == dig("70") + J_ + dig("52136"), "new X, new Y, W", m, n)
        rid = {"X": 0, "Y": 1, "W": "W"}
        sym = lambda t: {"a1": A[0], "aL": A[-1]}.get(t) or loc[int(t)]
        for table, O in ((RELOC_X, 0), (RELOC_Y, 1)):
            for st, dest in table.items():
                u, v = map(sym, st.split("->"))
                expect(tags.get((rid[dest], u, v)) == ("old", O), "relocation table", st, dest, m, n)

        def tag(r, st):
            t = tags.get((r,) + st, ("old", r))
            return "new" if t[0] == "new" else {0: "X", 1: "Y"}[t[1]]
        for line in VISITS.replace("\n", "").split(";"):
            r, x, i_st, i_tag, _, o_st, o_tag = line.split()
            Lr = new[rid[r]]
            j = Lr.index(loc[int(x)])
            got_in, got_out = (Lr[j - 1], Lr[j]), (Lr[j], Lr[(j + 1) % len(Lr)])
            expect(list(got_in) == dig(i_st) and tag(rid[r], got_in) == i_tag and list(got_out) == dig(o_st)
                   and tag(rid[r], got_out) == o_tag, "visits table", line, m, n)
        name = {0: "X", 1: "Y", "W": "W"}
        for x, (fx, fy) in CHAINS.items():
            for O, want in ((0, fx), (1, fy)):
                if want:
                    Lo = rows[O]
                    u = Lo[Lo.index(loc[x]) - 1]
                    path, owner, _ = follow(new, npair, tags, new_home(tags, O, u, loc[x]), loc[x])
                    expect("".join(name[p] for p in path) + " " + name[owner] == want, "chains table", x, O, m, n)
    for (l, m), want in SMALL.items():                                    # section 6 table, with W
        rep = check.check_tripartite(K.small_case(l, m), l, m, m - 2)
        expect((rep["V"], rep["E"], rep["F"], rep["genus"], rep["W"]) == want + (want[3],), "section 6", l, m)


@test("T8 printed (F3): p_i <-> p'_(d+1-i) and every other start at v'")
def t8_f3(expect, M):
    for m, n in odd_pairs(3, min(M, 21)):
        s = m + n
        rot = K.base_embedding(m, m, n)
        g0 = check.check_tripartite(rot, m, m, n)["genus"]
        aux = K.quad_K4(s)
        for shift in range(s):   # shift = s-1 makes diamond_sum identify p_i with p'_(d+1-i) literally
            a2 = dict(aux, R0=aux["R0"][shift:] + aux["R0"][:shift])
            rep = check.check_multipartite(K.diamond_sum(rot, "a0", a2, "R0", lambda v: "a_" + str(v)), (m + 2, m, n))
            expect(rep["genus"] == g0 + (s - 2) // 2, "F3 genus", m, n, shift)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-m", type=int, default=51, help="largest m in the exhaustive ranges")
    M = ap.parse_args().max_m
    print("$ python3 " + " ".join(sys.argv) + "    (max m = %d; Python %s)" % (M, sys.version.split()[0]))
    t0 = time.time()
    for t in (t1, t1_random, t2_basic, t2_positions, t2_switch, t2_lm, t3, t3_model,
              t4_tables, t4_expand, t4_real, t5, t6_quad, t6_sum, t7, t8_s123, t8_s456, t8_f3):
        t(M)
    bad = [r for r in RESULTS if r[2]]
    total = sum(r[1] for r in RESULTS)
    print("SUMMARY: %s: %d tests, %d checks, %d failed tests, max m = %d, %.0fs"
          % ("ALL PASS" if not bad else "FAILURES", len(RESULTS), total, len(bad), M, time.time() - t0))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
