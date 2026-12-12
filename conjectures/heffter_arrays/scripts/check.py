#!/usr/bin/env python3
"""Tests of ../PROOF.md: the two finite checks, the bookkeeping of the labels, and the sets built.

    python3 check.py                     default: m <= 151, c <= 100 (about two minutes)
    python3 check.py --max-m 61 --max-c 40

  C0  the tables printed in ../PROOF.md (appendices A and B) are exactly those of data.json
  C1  Lemma 4 (base records), symbolically in T, and the list of shapes needed (Lemma 3)
  C2  Lemmas 8 and 9(b) (patterns), symbolically in x, y, u, v, z
  C3  Lemmas 5(b), 6, 7 and 9(a), numerically for T <= 80: base labels and free intervals
      partition 1..D+12T, the closed forms of X, Y, V, and the segments (every admissible
      cut of T) or groups of ten use each label of the two lines, and of E, exactly once
  C4  Theorem 1: every admissible (m, k, c) in range built by construct.py and tested from
      scratch against Definition 1; also random larger cases
  C5  negative controls: corrupted data must be rejected

This file reads data.json with its own parser.  Only C4 calls construct.py (to build the
sets); the test of a set uses nothing from construct.py.
"""
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------- own parser
def affine(text):
    """Parse a sum of terms like 'x', '12', '4T', 'u+v-3' into {symbol: coefficient}."""
    form, i, text = {}, 0, text.replace(" ", "")
    while i < len(text):
        sign = 1
        if text[i] in "+-":
            sign = -1 if text[i] == "-" else 1
            i += 1
        j = i
        while j < len(text) and text[j].isdigit():
            j += 1
        coef = int(text[i:j]) if j > i else 1
        if j < len(text) and text[j].isalpha():
            sym, j = text[j], j + 1
        else:
            sym = "1"
        if sym not in ("1", "x", "y", "u", "v", "z", "T") or (j == i and sym == "1"):
            raise ValueError("bad term in %r" % text)
        form[sym] = form.get(sym, 0) + sign * coef
        i = j
    return {s: c for s, c in form.items() if c}


def signed(text):
    if text.startswith("-(") and text.endswith(")"):
        return -1, affine(text[2:-1])
    if text.startswith("-"):
        return -1, affine(text[1:])
    return 1, affine(text)


def block(rows):
    return [[signed(e) for e in r.split()] for r in rows]


def key_of(form):
    return tuple(sorted(form.items()))


def lines(blk):
    return list(blk) + [[r[j] for r in blk] for j in range(len(blk[0]))]


def line_sum(line):
    tot = {}
    for s, f in line:
        for sym, c in f.items():
            tot[sym] = tot.get(sym, 0) + s * c
    return {sym: c for sym, c in tot.items() if c}


# ---------------------------------------------------------------- C0: PROOF.md = data.json
def c0(data):
    """Read the code blocks under the '#### ' headings of the appendices of PROOF.md."""
    path = os.path.join(HERE, "..", "PROOF.md")
    with open(path) as fh:
        text = fh.read()
    printed = []
    for chunk in text.split("\n#### ")[1:]:
        head, rest = chunk.split("\n", 1)
        body = rest.split("```text\n", 1)[1].split("```", 1)[0]
        blocks = [[" ".join(r.split()) for r in b.strip("\n").split("\n")] for b in body.split("\n\n")]
        printed.append((head, blocks))
    want = [p["blocks"] for p in data["patterns"]] + [r["blocks"] for r in data["base_records"]]
    want = [[[" ".join(r.split()) for r in b] for b in bl] for bl in want]
    fails = []
    if len(printed) != len(want):
        fails.append("%d printed tables, %d in data.json" % (len(printed), len(want)))
    for (head, got), w in zip(printed, want):
        if got != w:
            fails.append("differs: " + head)
    for (head, _), r in zip(printed[7:], data["base_records"]):
        if "g = (%s)" % ", ".join(map(str, r["group_sizes"])) not in head:
            fails.append("group sizes in heading: " + head)
    return fails, len(printed)


# ---------------------------------------------------------------- C1: base records
def shapes_needed(max_m, max_c):
    """Lemma 3, recomputed from the text: the shapes (k, heights) of the base."""
    out = set()
    for k in (3, 5):
        for m in range(5, max_m + 1, 2):
            for c in range(1, max_c + 1):
                if (m * k * c) % 4 not in (0, 3) or (k == 5 and m == 5):
                    continue
                if m == 5:
                    b = next(b for b in (1, 4, 5, 8) if (c - b) % 8 == 0 and c >= b)
                    out.add((3, (5,) * b))
                    continue
                h = 7 if m % 4 == 3 else 9
                p = (m - h) // 4
                b = next(b for b in (1, 2, 3, 4) if (c - b) % 4 == 0)
                e = (p * c) % 2
                out.add((k, (h,) * b + (4,) * e))
    return out


TABLE_LEMMA3 = {(3, 7): [(3, 0), (3, 1), (4, 0)], (3, 9): [(1, 0), (1, 1), (4, 0)],
                (5, 7): [(1, 0), (1, 1), (4, 0)], (5, 9): [(3, 0), (3, 1), (4, 0)]}


def check_base(rec):
    """Lemma 4 for one record.  Returns a list of failures (empty = pass)."""
    bad = []
    k, hs = rec["width"], rec["heights"]
    blks = [block(b) for b in rec["blocks"]]
    a = 1 if hs[0] == 5 else 0
    if [len(b) for b in blks] != hs or any(len(r) != k for b in blks for r in b):
        bad.append("dimensions")
    cells = [f for b in blks for r in b for (_, f) in r]
    D = len(cells)
    if any(set(f) - {"1", "T"} for f in cells):
        bad.append("symbol other than T")
    consts = sorted(f.get("1", 0) for f in cells)
    if consts != list(range(1, D + 1)):
        bad.append("constants are not 1..D")
    weight = {f.get("1", 0): f.get("T", 0) for f in cells}
    ws = [weight.get(i, -1) for i in range(1, D + 1)]
    if any(w < 0 or w > 12 for w in ws) or any(ws[i] > ws[i + 1] for i in range(D - 1)):
        bad.append("weights not nondecreasing in 0..12")
    g = [ws.count(j) for j in range(13)]
    if g != rec["group_sizes"]:
        bad.append("group sizes differ from the stored ones")
    if not (g[1] == 0 and g[3] == 0 and g[6] == g[0] - a and g[10] == g[0] + 1 + a
            and g[5] + g[7] == g[2] and g[9] + g[11] == g[2]):
        bad.append("relations (R) on the group sizes fail")
    for b in blks:
        for ln in lines(b):
            if line_sum(ln):
                bad.append("line sum %s" % line_sum(ln))
    return bad


def c1(data):
    recs = data["base_records"]
    fails = []
    for rec in recs:
        for f in check_base(rec):
            fails.append("%s %s: %s" % (rec["width"], rec["heights"], f))
    have = {(r["width"], tuple(r["heights"])) for r in recs}
    need = shapes_needed(399, 399)
    table = {(k, (h,) * b + (4,) * e) for (k, h), l in TABLE_LEMMA3.items() for b, e in l}
    table |= {(3, (5,) * b) for b in (1, 4, 5, 8)}
    if not (have == need == table) or len(recs) != 16:
        fails.append("records %s, needed %s, table %s" % (sorted(have), sorted(need), sorted(table)))
    return fails, sum(len(lines(block(b))) for r in recs for b in r["blocks"])


# ---------------------------------------------------------------- C2: patterns
def seg_labels(n, width):
    """The labels of a segment of n steps (section 5), as affine forms."""
    L = []
    for j in range(n):
        L += [{"x": 1, "1": 2 * j}, {"y": 1, "1": -j}, {"x": 1, "y": 1, "1": j},
              {"u": 1, "1": 2 * j}, {"v": 1, "1": -j}, {"u": 1, "v": 1, "1": j}]
    if width == 5:
        L += [{"z": 1, "1": j} for j in range(4 * n)]
    return [{s: c for s, c in f.items() if c} for f in L]


def group_labels():
    """The sixty labels of a group of ten steps (section 6)."""
    L = [{"x": 1, "1": j} for j in range(1, 21)]
    L += [{"y": 1, "1": -j} for j in range(10)] + [{"x": 1, "y": 1, "1": j} for j in range(10)]
    L += [{"v": 1, "1": -j} for j in range(10)] + [{"x": 1, "v": 1, "1": 3 + j} for j in range(10)]
    return [{s: c for s, c in f.items() if c} for f in L]


def rename(blk, mp):
    return [[(s, {mp.get(k, k): c for k, c in f.items()}) for (s, f) in r] for r in blk]


SPEC = {"S3_2": (3, 2, [4]), "S5_2": (5, 2, [4]), "S3_7": (3, 7, [7]), "S3_9": (3, 9, [9]),
        "S5_7": (5, 7, [7, 7]), "S5_9": (5, 9, [9, 9]), "F3_5": (3, 10, [5, 5, 5, 5])}


def check_pattern(p):
    bad = []
    width, n, hs = SPEC[p["name"]]
    blks = [block(b) for b in p["blocks"]]
    if p["name"] in ("S3_7", "S3_9"):          # used twice: as printed, and with u, v for x, y
        blks = blks + [rename(blks[0], {"x": "u", "y": "v"})]
        hs = hs * 2
    if [len(b) for b in blks] != hs or any(len(r) != width for b in blks for r in b):
        bad.append("dimensions")
    for b in blks:
        for ln in lines(b):
            if line_sum(ln):
                bad.append("line sum %s" % line_sum(ln))
    want = group_labels() if p["name"] == "F3_5" else seg_labels(n, width)
    got = sorted(key_of(f) for b in blks for r in b for (_, f) in r)
    if got != sorted(key_of(f) for f in want):
        bad.append("labels are not exactly the segment's labels")
    return bad


def c2(data):
    fails = []
    names = sorted(p["name"] for p in data["patterns"])
    if names != sorted(SPEC):
        fails.append("pattern names %s" % names)
    for p in data["patterns"]:
        fails += ["%s: %s" % (p["name"], f) for f in check_pattern(p)]
    return fails, len(data["patterns"])


# ---------------------------------------------------------------- C3: intervals and segments
def c3(data, max_T=80):
    fails, n = [], 0
    for rec in data["base_records"]:
        k, hs, g = rec["width"], rec["heights"], rec["group_sizes"]
        a = 1 if hs[0] == 5 else 0
        h = hs[0]
        D = sum(g)
        G = [sum(g[: j + 1]) for j in range(13)]
        w = [j for j in range(13) for _ in range(g[j])]
        Ts = range(0, max_T + 1, 10) if a else range(0, max_T + 1)
        for T in Ts:
            base = [i + 1 + T * w[i] for i in range(D)]
            I = {j: list(range(G[j - 1] + (j - 1) * T + 1, G[j - 1] + j * T + 1)) for j in range(1, 13)}
            allv = base + [x for j in I for x in I[j]]
            n += 1
            if sorted(allv) != list(range(1, D + 12 * T + 1)):
                fails.append("partition %s T=%d" % (hs, T))
            # closed forms of section 4 for X, Y, V
            closed = [(g[0], G[5] + 6 * T, G[9] + 10 * T), (g[0] + g[2] + 2 * T, G[4] + 5 * T, G[8] + 9 * T)]
            names = [(1, 2, 6, 7, 10, 11), (3, 4, 5, 8, 9, 12)]
            line_sets = []
            for (X, Y, V), (l1, l2, p1, p2, q1, q2) in zip(closed, names):
                low, P, Pl, Q, Ql = I[l1] + I[l2], I[p1], I[p2], I[q1], I[q2]
                ok = (low == list(range(X + 1, X + 2 * T + 1)) and (T == 0 or (P[-1] == Y and Q[-1] == V
                      and Pl[0] == X + Y + 1 - a and Ql[0] == X + V + 2 + a)))
                if not ok:
                    fails.append("equation (1) %s T=%d" % (hs, T))
                line_sets.append((X, Y, V, sorted(low + P + Pl + Q + Ql)))
            # the splits T = f + h q of section 5 (f even), or T = 10 q (section 6)
            splits = [(T, 0)] if a else [(f, (T - f) // h) for f in range(0, T + 1, 2) if (T - f) % h == 0]
            for f, q in splits:
                zs, z = [], D + 12 * T + 1
                for X, Y, V, want in line_sets:
                    used = []
                    if a:
                        for i in range(0, T, 10):
                            x, y, v = X + 2 * i, Y - i, V - i
                            used += list(range(x + 1, x + 21)) + list(range(y - 9, y + 1))
                            used += list(range(x + y, x + y + 10)) + list(range(v - 9, v + 1))
                            used += list(range(x + v + 3, x + v + 13))
                    else:
                        i = 0
                        for nn in [2] * (f // 2) + [h] * q:
                            x, y, u, v = X + 1 + 2 * i, Y - i, X + 2 + 2 * i, V - i
                            for j in range(nn):
                                used += [x + 2 * j, y - j, x + y + j, u + 2 * j, v - j, u + v + j]
                            if k == 5:
                                zs += list(range(z, z + 4 * nn))
                                z += 4 * nn
                            i += nn
                    if sorted(used) != want:
                        fails.append("segments %s T=%d f=%d" % (hs, T, f))
                if k == 5 and sorted(zs) != list(range(D + 12 * T + 1, D + 20 * T + 1)):
                    fails.append("extra interval %s T=%d f=%d" % (hs, T, f))
    return fails, n


# ---------------------------------------------------------------- C4: the theorem
def is_ihs(arrays, m, k, c):
    """Definition 1: c arrays m x k, nonzero integers, every row and column sums to 0,
    absolute values exactly 1..mkc, each once over the whole set."""
    if len(arrays) != c:
        return False
    absvals = []
    for A in arrays:
        if len(A) != m or any(len(r) != k for r in A):
            return False
        if any(not isinstance(e, int) or e == 0 for r in A for e in r):
            return False
        if any(sum(r) for r in A) or any(sum(r[j] for r in A) for j in range(k)):
            return False
        absvals += [abs(e) for r in A for e in r]
    return sorted(absvals) == list(range(1, m * k * c + 1))


def admissible(max_m, max_c):
    for k in (3, 5):
        for m in range(5 if k == 3 else 7, max_m + 1, 2):
            for c in range(1, max_c + 1):
                if (m * k * c) % 4 in (0, 3):
                    yield m, k, c


def c4(max_m, max_c, n_random=40, seed=2026):
    sys.path.insert(0, HERE)
    import construct
    d = construct.load()
    fails, count = [], {3: 0, 5: 0}
    cases = list(admissible(max_m, max_c))
    rnd = random.Random(seed)
    while n_random:
        k = rnd.choice((3, 5))
        m, c = rnd.randrange(max_m + 2, 3 * max_m + 2, 2), rnd.randint(1, 3 * max_c)
        if (m * k * c) % 4 in (0, 3):
            cases.append((m, k, c))
            n_random -= 1
    for m, k, c in cases:
        try:
            ok = is_ihs(construct.build(m, k, c, d), m, k, c)
        except Exception as ex:  # noqa: BLE001
            ok = False
        if ok:
            count[k] += 1
        else:
            fails.append((m, k, c))
    return fails, count, len(cases)


# ---------------------------------------------------------------- C5: negative controls
def c5(data):
    import copy
    caught = []
    # 1. flip the sign of one base entry
    d = copy.deepcopy(data)
    r = d["base_records"][3]["blocks"][0]
    e = r[0].split()
    e[0] = e[0][2:-1] if e[0].startswith("-(") else "-(" + e[0] + ")"
    r[0] = " ".join(e)
    caught.append(bool(check_base(d["base_records"][3])))
    # 2. change the weight of one base entry by one
    d = copy.deepcopy(data)
    r = d["base_records"][0]["blocks"][0]
    r[0] = r[0].replace("14+11T", "14+10T")
    caught.append(bool(check_base(d["base_records"][0])))
    # 3. swap two entries of one column between two rows of a pattern
    d = copy.deepcopy(data)
    p = d["patterns"][2]["blocks"][0]
    a, b = p[0].split(), p[1].split()
    a[0], b[0] = b[0], a[0]
    p[0], p[1] = " ".join(a), " ".join(b)
    caught.append(bool(check_pattern(d["patterns"][2])))
    # 4. replace one label of a pattern by a label outside the segment (v-1 -> v-2)
    d = copy.deepcopy(data)
    p = d["patterns"][0]["blocks"][0]
    p[3] = p[3].replace("v-1", "v-2")
    caught.append(bool(check_pattern(d["patterns"][0])))
    # 5. a set with one entry negated, and a set with two labels interchanged across arrays
    sys.path.insert(0, HERE)
    import construct
    arr = construct.build(11, 5, 8)
    bad1 = [[list(r) for r in A] for A in arr]
    bad1[2][3][1] = -bad1[2][3][1]
    caught.append(not is_ihs(bad1, 11, 5, 8))
    bad2 = [[list(r) for r in A] for A in arr]
    bad2[0][0][0], bad2[1][0][0] = bad2[1][0][0], bad2[0][0][0]
    caught.append(not is_ihs(bad2, 11, 5, 8))
    return caught


def main():
    args = sys.argv[1:]
    max_m = int(args[args.index("--max-m") + 1]) if "--max-m" in args else 151
    max_c = int(args[args.index("--max-c") + 1]) if "--max-c" in args else 100
    with open(os.path.join(HERE, "data.json")) as fh:
        data = json.load(fh)
    print("$ python3 check.py --max-m %d --max-c %d   (Python %s)" % (max_m, max_c, sys.version.split()[0]))
    ok_all = True

    def report(name, fails, detail):
        nonlocal ok_all
        ok_all &= not fails
        print("%s  %s  %s" % ("PASS" if not fails else "FAIL", name, detail))
        for f in fails[:10]:
            print("      ", f)

    t = time.time()
    f, nt = c0(data)
    report("C0 tables printed in PROOF.md = data.json", f, "%d tables" % nt)
    f, nl = c1(data)
    report("C1 Lemma 4: 16 base records, symbolic in T; Lemma 3: shapes needed (m, c < 400)",
           f, "%d lines" % nl)
    f, npat = c2(data)
    report("C2 Lemmas 8, 9(b): 7 patterns, symbolic in x, y, u, v, z; labels = segment labels", f,
           "%d patterns" % npat)
    f, nT = c3(data)
    report("C3 Lemmas 5(b), 6, 7, 9(a): labels partition 1..mkc (T <= 80, every cut of T)",
           f, "%d (record, T) pairs" % nT)
    f, cnt, ncases = c4(max_m, max_c)
    report("C4 Theorem 1: IHS(m,k;c) built and tested from scratch", f,
           "k=3: %d sets, k=5: %d sets (%d admissible with m <= %d, c <= %d, plus 40 random"
           " with m <= %d, c <= %d)" % (cnt[3], cnt[5], ncases - 40, max_m, max_c, 3 * max_m, 3 * max_c))
    caught = c5(data)
    report("C5 negative controls: corrupted data or sets rejected", [] if all(caught) else ["missed"],
           "%d of %d caught" % (sum(caught), len(caught)))
    print("SUMMARY: %s, %.0fs" % ("ALL PASS" if ok_all else "SOME TESTS FAILED", time.time() - t))
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main())
