#!/usr/bin/env python3
"""Build an integer Heffter array set IHS(m, k; c), k = 3 or 5, as in ../PROOF.md.

    python3 construct.py M K C           print the c arrays, one after another, and verify them
    python3 construct.py M K C --json    print them as a JSON list of arrays instead

The set exists when m is odd, m*k*c = 0 or 3 (mod 4), and m >= 5 (k = 3) or m >= 7 (k = 5).
The construction reads its data from data.json next to this file.  Section numbers in the
comments are those of ../PROOF.md.  Plain Python 3, standard library only.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
VARS = ("x", "y", "u", "v", "z", "T")


# ---------------------------------------------------------------- reading the data
def parse_affine(text):
    """'x+y+3' -> {'x': 1, 'y': 1, '1': 3};  '14+4T' -> {'1': 14, 'T': 4}."""
    form = {}
    for sign, coef, var in re.findall(r"([+-]?)(\d*)([a-zA-Z]?)", text.replace(" ", "")):
        if not coef and not var:
            continue
        c = int(coef) if coef else 1
        if sign == "-":
            c = -c
        key = var if var else "1"
        if key != "1" and key not in VARS:
            raise ValueError("unknown symbol %r in %r" % (key, text))
        form[key] = form.get(key, 0) + c
    return {k: c for k, c in form.items() if c != 0}


def parse_entry(text):
    """A signed label: returns (sign, affine form)."""
    if text.startswith("-(") and text.endswith(")"):
        return -1, parse_affine(text[2:-1])
    if text.startswith("-"):
        return -1, parse_affine(text[1:])
    return 1, parse_affine(text)


def parse_block(rows):
    return [[parse_entry(e) for e in row.split()] for row in rows]


def load(path=None):
    with open(path or os.path.join(HERE, "data.json")) as fh:
        data = json.load(fh)
    bases = {}
    for rec in data["base_records"]:
        key = (rec["width"], tuple(rec["heights"]))
        bases[key] = {"g": rec["group_sizes"], "blocks": [parse_block(b) for b in rec["blocks"]]}
    patterns = {p["name"]: [parse_block(b) for b in p["blocks"]] for p in data["patterns"]}
    return bases, patterns


def evaluate(form, values):
    return form.get("1", 0) + sum(c * values[k] for k, c in form.items() if k != "1")


def instantiate(block, values):
    return [[s * evaluate(f, values) for (s, f) in row] for row in block]


# ---------------------------------------------------------------- section 3: the shape
def shape(m, k, c):
    """Return (base key, T, a, h, p, q, f) as in section 3 of PROOF.md."""
    if m % 2 == 0 or (m * k * c) % 4 not in (0, 3):
        raise ValueError("no IHS(%d,%d;%d): need m odd and mkc = 0, 3 (mod 4)" % (m, k, c))
    if k == 3 and m == 5:
        b = c % 8 or 8
        q = (c - b) // 8
        return (3, (5,) * b), 10 * q, 1, 5, 0, q, 0
    if k not in (3, 5) or m < 7:
        raise ValueError("Theorem covers k = 3 with m >= 5 and k = 5 with m >= 7")
    h = 7 if m % 4 == 3 else 9
    p = (m - h) // 4
    b = c % 4 or 4
    q = (c - b) // 4
    e = (p * c) % 2
    f = p * c - e
    return (k, (h,) * b + (4,) * e), h * q + f, 0, h, p, q, f


# ---------------------------------------------------------------- sections 4 to 7
def build(m, k, c, data=None):
    """Return the c arrays (lists of rows) of an IHS(m, k; c)."""
    bases, patterns = data or load()
    key, T, a, h, p, q, f = shape(m, k, c)
    rec = bases[key]
    g = rec["g"]
    D = sum(g)
    tall, fours = [], []                      # blocks of height h, blocks of height 4
    for blk in rec["blocks"]:                 # section 4: base labels i + jT
        arr = instantiate(blk, {"T": T})
        (tall if len(arr) == h else fours).append(arr)
    G = [sum(g[: j + 1]) for j in range(13)]  # G[j] = g_0 + ... + g_j
    end = lambda j: G[j - 1] + j * T          # last label of the free interval I_j
    z_next = D + 12 * T + 1                   # first label of the extra interval E (k = 5)
    for low, e1, e2 in ((1, 6, 10), (3, 5, 9)):   # the two lines of section 4
        X = end(low) - T                      # low interval is X+1 .. X+2T
        Y, V = end(e1), end(e2)
        if a == 1:                            # section 6: groups of ten steps
            for i in range(0, T, 10):
                vals = {"x": X + 2 * i, "y": Y - i, "v": V - i}
                tall += [instantiate(b, vals) for b in patterns["F3_5"]]
            continue
        i = 0                                 # section 5: segments of 2 steps, then of h steps
        for n in [2] * (f // 2) + [h] * q:
            vals = {"x": X + 1 + 2 * i, "y": Y - i, "u": X + 2 + 2 * i, "v": V - i, "z": z_next}
            if k == 5:
                z_next += 4 * n
            if n == 2:
                fours += [instantiate(b, vals) for b in patterns["S%d_2" % k]]
            elif k == 3:
                (blk,) = patterns["S3_%d" % h]
                swapped = dict(vals, x=vals["u"], y=vals["v"])
                tall += [instantiate(blk, vals), instantiate(blk, swapped)]
            else:
                tall += [instantiate(b, vals) for b in patterns["S5_%d" % h]]
            i += n
    if len(tall) != c or len(fours) != p * c:
        raise AssertionError("block count")
    # section 7: put p blocks of height four under each block of height h
    return [tall[t] + [row for blk in fours[t * p:(t + 1) * p] for row in blk] for t in range(c)]


# ---------------------------------------------------------------- an independent test
def is_ihs(arrays, m, k, c):
    """Definition 1 of PROOF.md, tested from scratch."""
    if len(arrays) != c:
        return False
    seen = []
    for A in arrays:
        if len(A) != m or any(len(r) != k for r in A):
            return False
        if any(sum(r) != 0 for r in A) or any(sum(r[j] for r in A) != 0 for j in range(k)):
            return False
        seen += [abs(e) for r in A for e in r]
    return sorted(seen) == list(range(1, m * k * c + 1))


def main(argv):
    if len(argv) < 4:
        print(__doc__)
        return 2
    m, k, c = map(int, argv[1:4])
    arrays = build(m, k, c)
    ok = is_ihs(arrays, m, k, c)
    if "--json" in argv:
        print(json.dumps(arrays))
    else:
        width = len(str(m * k * c)) + 2
        for t, A in enumerate(arrays, 1):
            print("array %d of %d" % (t, c))
            for row in A:
                print("".join(str(e).rjust(width) for e in row))
            print()
        print("IHS(%d,%d;%d): %s (rows and columns sum to 0; absolute values 1..%d each once)"
              % (m, k, c, "verified" if ok else "FAILED", m * k * c))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
