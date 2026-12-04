#!/usr/bin/env python3
"""Merge the JSON dumps of several consts.py processes into one summary."""
import json, sys
tot = {}
for fn in sys.argv[1:]:
    for name, e in json.load(open(fn)).items():
        t = tot.setdefault(name, dict(n=0, fail=0, eq=0, minm=None, minwhere=None, failwhere=None))
        t['n'] += e['n']; t['fail'] += e['fail']; t['eq'] += e['eq']
        if e['failwhere'] and not t['failwhere']: t['failwhere'] = e['failwhere']
        if e['minm'] is not None and (t['minm'] is None or e['minm'] < t['minm']): t['minm'] = e['minm']; t['minwhere'] = e['minwhere']
print("==== MERGED SUMMARY (name: count, fails, equalities, tightest relative margin (rhs-lhs)/rhs, where) ====")
for name, e in tot.items():
    mm = f"{e['minm']:.6g}" if e['minm'] is not None else "-"
    print(f"{name}: n={e['n']} fail={e['fail']} eq={e['eq']} min_margin={mm} at [{e['minwhere']}]" + (f" FIRST FAIL [{e['failwhere']}]" if e['fail'] else ""))
