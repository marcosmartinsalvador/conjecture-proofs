#!/usr/bin/env python3
"""The construction of the proof: an embedding of K_{l,m,n} of genus W(l,m,n) for odd
m >= n >= 3 and l >= m.

Usage:  python3 construct.py L M N      prints {"l","m","n","rotation"} as JSON.

Section numbers refer to ../PROOF.md.  Conventions (PROOF.md section 1).  The l vertices of the largest part are ROWS; the
s = m + n others are SYMBOLS, B = Z/m (residues, written 0..m-1) and C (marks).
A row is a cyclic list of all symbols.  A STEP is an occurrence (r, u, v) of
"u then v" in row r.  A PAIRING matches every step (r, u, v) with a reverse step
(t, v, u); each such pair is the square u, r, v, t.  The LINK at a symbol v sends
r to t whenever (r, u, v) is paired with (t, v, u).
"""
import json
import os
import sys
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------- section 1: rows, pairings, links, Lemmas 1, A, B

def steps(rows):
    return [(r, L[i], L[(i + 1) % len(L)]) for r, L in rows.items() for i in range(len(L))]


def check_pairing(rows, pair):
    """A pairing is an involution of the step occurrences onto reverse steps."""
    st = set(steps(rows))
    assert set(pair) == st, "the pairing does not cover exactly the steps"
    for a, b in pair.items():
        assert b in st and pair[b] == a and a != b, ("not an involution", a)
        assert (a[1], a[2]) == (b[2], b[1]), ("partner is not the reverse step", a, b)


def pair_unique_reverses(rows, pair):
    """Pair each unpaired step u->v with the reverse v->u when each occurs exactly once."""
    where = {}
    for r, u, v in steps(rows):
        where.setdefault((u, v), []).append(r)
    for (u, v), rs in where.items():
        back = where.get((v, u), [])
        if len(rs) == 1 and len(back) == 1:
            a, b = (rs[0], u, v), (back[0], v, u)
            if a not in pair and b not in pair:
                pair[a], pair[b] = b, a
    return pair


def links(rows, pair, symbols):
    """The link pi_v (section 1): pi_v(r) = t when eps(in(r, v)) = out(t, v)."""
    prev = {(r, L[i]): L[i - 1] for r, L in rows.items() for i in range(len(L))}
    out = {}
    for v in symbols:
        out[v] = {}
        for r in rows:
            t, a, b = pair[(r, prev[(r, v)], v)]
            out[v][r] = t
        assert sorted(map(repr, out[v].values())) == sorted(map(repr, rows)), ("link not a permutation", v)
    return out


def cycles(perm):
    seen, out = set(), []
    for x in perm:
        if x not in seen:
            c = []
            while x not in seen:
                seen.add(x)
                c.append(x)
                x = perm[x]
            out.append(c)
    return out


def bc_squares(pair, B, C):
    """For each (b, c), the set of pairs (squares) on the edge bc."""
    Bs, Cs = set(B), set(C)
    sq = {}
    for a, b in pair.items():
        _, u, v = a
        if (u in Bs and v in Cs) or (u in Cs and v in Bs):
            sq.setdefault((u, v) if u in Bs else (v, u), set()).add(frozenset((a, b)))
    return sq


def rotation_from_pairing(rows, pair, B=(), C=(), diag_pick=0):
    """"The rotation system of a system" (section 1): rows keep their lists, a symbol's
    rotation is its link with the diagonal bc inserted in one square of bc (r -> u -> t at v,
    t -> v -> r at u).  If one link has two cycles, interchange the successors of one element
    of each (proof of Lemma B).  Faces then as in Lemma 1."""
    syms = list(B) + list(C) if C else list(rows[next(iter(rows))])
    succ = {v: {("A", r): ("A", t) for r, t in lk.items()} for v, lk in links(rows, pair, syms).items()}
    sq = bc_squares(pair, B, C)
    for b in B:
        for c in C:
            assert (b, c) in sq, ("no square on bc", b, c)
            opts = sorted(sq[(b, c)], key=lambda fs: sorted(map(repr, fs)))
            (r, u, v), (t, _, _) = sorted(opts[diag_pick % len(opts)], key=repr)
            r, t = ("A", r), ("A", t)          # square u, r, v, t
            assert succ[v][r] == t and succ[u][t] == r, "arrow already subdivided"
            succ[v][r], succ[v][u] = u, t
            succ[u][t], succ[u][v] = v, r
    split = []
    for v in syms:
        cyc = cycles(succ[v])
        if len(cyc) == 2:
            x, y = cyc[0][0], cyc[1][0]
            succ[v][x], succ[v][y] = succ[v][y], succ[v][x]
            split.append(v)
        assert len(cycles(succ[v])) == 1, ("link with more than two cycles", v)
    assert len(split) <= 1
    rot = {("A", r): list(L) for r, L in rows.items()}
    for v in syms:
        x, L = next(iter(succ[v])), []
        while not L or x != L[0]:
            L.append(x)
            x = succ[v][x]
        rot[v] = L
    return rot


# ------------------------------------------- section 2: m rows by translation (k != 1)

def P_list(m, h):
    """P_h = (0, 1, ..., h, m-1, m-2, ..., h+1) (section 2)."""
    return list(range(h + 1)) + list(range(m - 1, h, -1))


def translated_system(m, n, switch=True):
    """Section 2.  Row r = P + r with c_p inserted after every marked position p (bare
    positions 1..k and h+1..h+k).  Pairing rule 1 (marks; each step occurs once) and rule 2
    (b -> b+1 at position j in row b-j with b+1 -> b at position h+j in row b+1+j).
    "The switch", odd k >= 3: on (3,4),(5,6),...,(m-2,m-1),(0,1) pair row b-1 with row b+3
    and row b-2 with row b+2.  Links: Lemmas 2.1 to 2.4."""
    assert m % 2 == 1 and n % 2 == 1 and m >= n >= 3
    h, k = (m - 1) // 2, (m - n) // 2
    assert k != 1
    P = P_list(m, h)
    bare = set(range(1, k + 1)) | set(range(h + 1, h + k + 1))
    B = list(range(m))
    C = [("c", p) for p in range(m) if p not in bare]
    rows = {}
    for r in range(m):
        rows[r] = []
        for p in range(m):
            rows[r].append((P[p] + r) % m)
            if p not in bare:
                rows[r].append(("c", p))
    pair = {}
    for b in range(m):
        for j in range(1, k + 1):
            a, c = ((b - j) % m, b, (b + 1) % m), ((b + 1 + j) % m, (b + 1) % m, b)
            pair[a], pair[c] = c, a
    pair_unique_reverses(rows, pair)
    check_pairing(rows, pair)
    if switch and k % 2 == 1:
        for b, b1 in [(b, b + 1) for b in range(3, m - 1, 2)] + [(0, 1)]:
            p1, p2 = ((b - 1) % m, b, b1), ((b - 2) % m, b, b1)
            n1, n2 = pair[p1], pair[p2]
            pair[p1], pair[n2], pair[p2], pair[n1] = n2, p1, n1, p2
        check_pairing(rows, pair)
    return rows, pair, B, C, {"h": h, "k": k, "P": P, "bare": bare}


# ------------------------------------------- section 3: the case k = 1, m >= 11

T_HEAD = "31204 14203 13204 14203 42301 12304 43102".split()


def T_word(m):
    """The word T of section 3: 31204 14203 13204 14203 42301 12304 43102 (31204 41203)^((m-7)/2)."""
    return T_HEAD + ["31204", "41203"] * ((m - 7) // 2)


def narrow_gap_system(m):
    """Section 3: h = (m-3)/2; slot i = position h+1+i is the step u -> u-1 (u = r-1-i) and
    carries v_d with d = T_{3-u}[i] (nothing if d = 0); position 1 is bare; every other
    position is fixed-marked.  Pairing as in section 3 (each step has a unique reverse)."""
    assert m % 2 == 1 and m >= 11
    h = (m - 3) // 2
    P = P_list(m, h)
    assert gcd((m + 1) // 2, m) == 1
    slots = list(range(h + 1, h + 6))
    T = T_word(m)
    B = list(range(m))
    C = [("c", p) for p in range(m) if p != 1 and p not in slots] + [("v", d) for d in "1234"]
    rows = {}
    for r in range(m):
        rows[r] = []
        for p in range(m):
            u = (P[p] + r) % m
            rows[r].append(u)
            if p in slots:
                d = T[(3 - u) % m][p - h - 1]
                if d != "0":
                    rows[r].append(("v", d))
            elif p != 1:
                rows[r].append(("c", p))
    pair = pair_unique_reverses(rows, {})
    check_pairing(rows, pair)
    return rows, pair, B, C, {"h": h, "k": 1, "P": P, "slots": slots, "T": T}


def l_eq_m_system(m, n):
    return narrow_gap_system(m) if m - n == 2 else translated_system(m, n)


# ------------------------------------------- section 5: one more row

def expand(A):
    """"Expanding an interval" (section 5): A_I = a1 a4 A'_I a2 a3, A_J = a3 a4 a1 a2 A'_J.
    Old steps a1a2, a2a3, a3a4, a4a5 go to J, I, J, I; new pairs a1->a4 / a4->a1 and
    zeta(A')->a2 / a2->zeta(A').  Returns A_I, A_J and tags (u,v) -> "old" or ("new", label)
    for the steps inside A_I and inside A_J.  (The Expansion Lemma is tested in run_tests.)"""
    assert len(A) % 4 == 1
    if len(A) == 1:
        return [A[0]], [A[0]], {}, {}
    a, b, c, d = A[:4]
    rI, rJ, tI, tJ = expand(A[4:])
    e = A[4]
    I, J = [a, d] + rI + [b, c], [c, d, a, b] + rJ
    tI, tJ = dict(tI), dict(tJ)
    tI[(a, d)] = tJ[(d, a)] = ("new", ("ad", a))
    tI[(rI[-1], b)] = tJ[(b, rJ[0])] = ("new", ("eb", a))
    tI[(d, e)] = tI[(b, c)] = tJ[(c, d)] = tJ[(a, b)] = "old"
    return I, J, tI, tJ


def repair(old_rows, old_pair, new_rows, tags):
    """The relocation of section 5: every old step keeps its old mate at its new
    occurrence (tags say where each old step went); new steps with equal labels pair."""
    loc, new, old_steps = {}, {}, set(steps(old_rows))
    for key in steps(new_rows):
        t = tags.get(key, ("old", key[0]))
        if t[0] == "old":
            o = (t[1], key[1], key[2])
            assert o in old_steps and o not in loc, ("bad old step", key)
            loc[o] = key
        else:
            new.setdefault(t[1], []).append(key)
    if old_pair is None:                       # bare tables, without the rest of a system
        return {k: v for ks in new.values() for k, v in (ks, ks[::-1])}
    assert len(loc) == len(old_pair), "an old step was lost"
    pair = {loc[o]: loc[p] for o, p in old_pair.items()}
    for ks in new.values():
        assert len(ks) == 2, ks
        pair[ks[0]], pair[ks[1]] = ks[1], ks[0]
    check_pairing(new_rows, pair)
    return pair


OLD_X = dict(zip("70 01 12 23 34 45 56 67".split(), "WXYYXWXW"))   # old X step -> new row
OLD_Y = dict(zip("72 21 13".split(), "XWW"))                        # old Y step -> new row


def add_row_odd(rows, pair, X, Y, W, loc):
    """"The new rows" (section 5): X = 7 0 1 2 3 [4] 5 6, Y = 7 2 1 3 R (section 4) become
    new X = 0 1 7 2 5 6 3 [4]_I, new Y = 7 1 2 3 R, W = 7 0 [4]_J 5 2 1 3 6, with the
    relocation table OLD_X / OLD_Y and new pairs zeta->0/0->zeta, 1->7/7->1, 2->5/5->2,
    3->6/6->3 (Lemma D).  loc maps local names 0,1,2,3,5,6,7 to symbols."""
    def rot(L, x):
        i = L.index(x)
        return L[i:] + L[:i]
    oX, oY = rot(rows[X], loc[7]), rot(rows[Y], loc[7])
    assert oX[:5] == [loc[i] for i in (7, 0, 1, 2, 3)] and oX[-2:] == [loc[5], loc[6]]
    assert oY[:4] == [loc[i] for i in (7, 2, 1, 3)]
    A, rest = oX[5:-2], oY[4:]
    I, J, tI, tJ = expand(A)
    s = lambda ch, role: (A[0] if role else A[-1]) if ch == "4" else loc[int(ch)]
    new = dict(rows)
    new[X] = [s(c, 0) for c in "0172563"] + I
    new[W] = [loc[7], loc[0]] + J + [s(c, 0) for c in "52136"]
    new[Y] = [s(c, 0) for c in "7123"] + rest
    name = {"X": X, "Y": Y, "W": W}
    tags = {}
    for st, nr in OLD_X.items():
        tags[(name[nr], s(st[0], 0), s(st[1], 1))] = ("old", X)
    for st, nr in OLD_Y.items():
        tags[(name[nr], s(st[0], 0), s(st[1], 1))] = ("old", Y)
    for (u, v), t in tI.items():
        tags[(X, u, v)] = ("old", X) if t == "old" else t
    for (u, v), t in tJ.items():
        tags[(W, u, v)] = ("old", X) if t == "old" else t
    tags[(X, I[-1], loc[0])] = tags[(W, loc[0], J[0])] = ("new", "04")
    tags[(X, loc[1], loc[7])] = tags[(Y, loc[7], loc[1])] = ("new", "17")
    tags[(X, loc[2], loc[5])] = tags[(W, loc[5], loc[2])] = ("new", "25")
    tags[(W, loc[3], loc[6])] = tags[(X, loc[6], loc[3])] = ("new", "36")
    assert all(st in tags for st in steps({X: new[X], W: new[W]})), "untagged step"
    return new, repair(rows, pair, new, tags), tags


def odd_k_locals(rows, m):
    """Local names of section 4: X = row 0, Y = row 1; local 0,1,2,3 = residue 0, c_0,
    residue 1, residue 2; 7 = c_(m-1); 5, 6 = the last two symbols before 7 in X."""
    loc = {0: 0, 1: ("c", 0), 2: 1, 3: 2, 7: ("c", m - 1)}
    X = rows[0]
    i = X.index(loc[7])
    loc[5], loc[6] = X[i - 2], X[i - 1]
    return loc


def add_row_even(rows, pair, R, zpos, W):
    """Not a step of PROOF.md; used only to build a quadrangular K_{3,s} (quad_K3).
    Split row R as (z, A) with s-1 letters in A, replace it by (z, A_I) and add (z, A_J),
    old z->a1 in the first, old aL->z in the second, new pair zeta(A)->z / z->zeta(A).
    By the Expansion Lemma (alpha = omega = z) all links keep their cycle structure."""
    L = rows[R][zpos:] + rows[R][:zpos]
    z, A = L[0], L[1:]
    I, J, tI, tJ = expand(A)
    new = dict(rows)
    new[R], new[W] = [z] + I, [z] + J
    tags = {(R, z, I[0]): ("old", R), (W, J[-1], z): ("old", R),
            (R, I[-1], z): ("new", "za"), (W, z, J[0]): ("new", "za")}
    for (u, v), t in tI.items():
        tags[(R, u, v)] = ("old", R) if t == "old" else t
    for (u, v), t in tJ.items():
        tags[(W, u, v)] = ("old", R) if t == "old" else t
    return new, repair(rows, pair, new, tags), tags


# ---------------------- quadrangular K_{3,s}, K_{4,s} ((F2), Remark in section 1); (F3)

def quad_K4(s):
    """The Remark after Lemma B, with R0, R1, R2, R3 = D1, U1, D2, U2: at symbol i the
    rotation is D1 U1 D2 U2 (i even) or D1 U2 D2 U1 (i odd).  s even."""
    assert s % 2 == 0
    fw, bw = list(range(s)), list(range(s - 1, -1, -1))
    rot = {"R0": bw, "R1": fw, "R2": bw, "R3": fw}
    for i in range(s):
        rot[i] = ["R0", "R1", "R2", "R3"] if i % 2 == 0 else ["R0", "R3", "R2", "R1"]
    return rot


def quad_K3(s):
    """A quadrangular K_{3,s}, s = 2 mod 4.  PROOF.md takes its existence from (F2) (Ringel);
    here it is built as the planar K_{2,s} (rows 0..s-1 forwards and backwards, i -> i+1
    paired with its reverse) plus one row by add_row_even, and checked by check.py."""
    assert s % 4 == 2
    rows = {0: list(range(s)), 1: list(range(s - 1, -1, -1))}
    pair = {}
    for i in range(s):
        a, b = (0, i, (i + 1) % s), (1, (i + 1) % s, i)
        pair[a], pair[b] = b, a
    rows, pair, _ = add_row_even(rows, pair, 0, 0, 2)
    rot = rotation_from_pairing(rows, pair)
    return {("R%d" % r[1] if isinstance(r, tuple) else r): [("R%d" % x[1] if isinstance(x, tuple) else x) for x in L]
            for r, L in rot.items()}


def diamond_sum(G1, x, G2, y, fresh):
    """(F3), the diamond sum: delete x from G1 and y from G2 (equal degrees), identify the
    i-th neighbour of x with the (-i)-th neighbour of y (the opposite cyclic order; PROOF.md
    writes p_i <-> p'_(d+1-i), which is this one after starting the list at y one place
    earlier), and at each identified vertex concatenate the two lists cut at the deleted
    centres.  fresh(v) renames the other vertices of G2."""
    Wx, Wy = G1[x], G2[y]
    d = len(Wx)
    assert len(Wy) == d
    name = {Wy[j]: Wx[(-j) % d] for j in range(d)}
    name.update({v: fresh(v) for v in G2 if v != y and v not in name})
    cut = lambda L, c: L[L.index(c) + 1:] + L[:L.index(c)]
    out = {v: list(L) for v, L in G1.items() if v != x}
    for v, L in G2.items():
        if v == y:
            continue
        mine = [name[u] for u in (cut(L, y) if y in L else L)]
        out[name[v]] = cut(G1[name[v]], x) + mine if v in Wy else mine
    return out


# ------------------------------------------- sections 6 to 8: the final embedding

def relabel(rot, B, C):
    """Residues -> b0.., marks -> c0.., rows -> a0.. (in a fixed order)."""
    rows = sorted((v for v in rot if v not in set(B) | set(C)), key=repr)
    nm = {b: "b%d" % i for i, b in enumerate(B)}
    nm.update({c: "c%d" % i for i, c in enumerate(C)})
    nm.update({r: "a%d" % i for i, r in enumerate(rows)})
    return {nm[v]: [nm[w] for w in L] for v, L in rot.items()}


def small_case(l, m):
    with open(os.path.join(HERE, "small_cases.json")) as f:
        for case in json.load(f)["cases"]:
            if (case["l"], case["m"]) == (l, m):
                return case["rotation"]
    raise KeyError((l, m))


def base_embedding(l, m, n):
    """l = m or l = m + 1, by the case split of section 8: small maps of section 6;
    l = m by Lemma A (k even) or Lemma B (k odd); l = m+1 by section 5 and Lemma A (k odd)
    or Lemma 7.2 (k even)."""
    s, k = m + n, (m - n) // 2
    if k == 1 and m < 11:
        return small_case(l, m)
    rows, pair, B, C, _ = l_eq_m_system(m, n)
    if l == m:
        return relabel(rotation_from_pairing(rows, pair, B, C), B, C)
    if k % 2 == 1:
        rows, pair, _ = add_row_odd(rows, pair, 0, 1, "W", odd_k_locals(rows, m))
        return relabel(rotation_from_pairing(rows, pair, B, C), B, C)
    rot = relabel(rotation_from_pairing(rows, pair, B, C), B, C)
    return diamond_sum(rot, "a0", quad_K3(s), "R0", lambda v: "a" + v)


def add_two_rows(rot):
    """Lemma 7.1: diamond sum with the quadrangular K_{4,s} at a row, l -> l + 2."""
    rows = sorted((v for v in rot if v[0] == "a"), key=lambda v: (len(v), v))
    s = len(rot[rows[0]])
    used = len(rot)
    return diamond_sum(rot, rows[-1], quad_K4(s), "R0", lambda v: "a%d_%s" % (used, v))


def tidy(rot):
    """Rename the rows a0, a1, ... (in a fixed order)."""
    rows = sorted((v for v in rot if v[0] == "a"), key=lambda v: (len(v), v))
    nm = {v: v for v in rot}
    nm.update({r: "a%d" % i for i, r in enumerate(rows)})
    return {nm[v]: [nm[w] for w in L] for v, L in rot.items()}


def embedding(l, m, n):
    """Rotation system of K_{l,m,n} of genus W(l,m,n), for odd m >= n >= 3 and l >= m
    (section 8: l = m or m+1, then Lemma 7.1)."""
    assert m % 2 == 1 and n % 2 == 1 and l >= m >= n >= 3
    base = m if (l - m) % 2 == 0 else m + 1
    rot = base_embedding(base, m, n)
    for _ in range((l - base) // 2):
        rot = add_two_rows(rot)
    return tidy(rot)


if __name__ == "__main__":
    l, m, n = map(int, sys.argv[1:4])
    print(json.dumps({"l": l, "m": m, "n": n, "rotation": embedding(l, m, n)}))
