#!/usr/bin/env python3
"""Independent check of the order-18 table in Proof.lean (no Lean involved).

Reads the list `rows` literally from Proof.lean (the same table that `result` uses) and
checks, from the definitions:
  (a) f is a Latin square (every row and every column is a permutation of 0..17);
  (b) the recursive derivative g(a, b) = f(b, f(a, b)) is a Latin square;
  (c) the code {(a, b, f(a,b), f(b, f(a,b)))} has 324 distinct words and minimum Hamming
      distance >= 3 (all 324*323/2 pairs are compared directly).
Optionally compares the table with a JSON copy of it (a list of 18 rows).

Usage: python3 -I verify_table.py [path/to/Proof.lean] [path/to/q18_table.json]
"""
import itertools
import json
import os
import re
import sys

Q = 18
here = os.path.dirname(os.path.abspath(__file__))
proof = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "Proof.lean")
text = open(proof, encoding="utf-8").read()
m = re.search(r"def rows : List \(List ℕ\) := \[(.*?)\n\]", text, re.S)
assert m, "table not found in Proof.lean"
f = [[int(x) for x in r.split(",")] for r in re.findall(r"\[([0-9, ]+)\]", m.group(1))]

assert len(f) == Q and all(len(r) == Q for r in f), "table is not 18 x 18"
assert all(0 <= x < Q for r in f for x in r), "entry out of range"
full = set(range(Q))


def is_latin(t):
    rows_ok = all(set(t[a]) == full for a in range(Q))
    cols_ok = all({t[a][b] for a in range(Q)} == full for b in range(Q))
    return rows_ok and cols_ok


g = [[f[b][f[a][b]] for b in range(Q)] for a in range(Q)]
words = [(a, b, f[a][b], f[b][f[a][b]]) for a in range(Q) for b in range(Q)]
dmin = min(sum(x != y for x, y in zip(u, v)) for u, v in itertools.combinations(words, 2))

print("(a) f is Latin:                 ", is_latin(f))
print("(b) derivative is Latin:        ", is_latin(g))
print("(c) distinct words:             ", len(set(words)), "of", Q * Q)
print("(c) minimum Hamming distance:   ", dmin)
ok = is_latin(f) and is_latin(g) and len(set(words)) == Q * Q and dmin >= 3

if len(sys.argv) > 2:
    other = json.load(open(sys.argv[2]))
    same = other == f
    print("table equals", sys.argv[2], ":", same)
    ok = ok and same

print("ALL CHECKS PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
