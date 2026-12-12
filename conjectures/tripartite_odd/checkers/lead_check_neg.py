#!/usr/bin/env python3
"""Negative controls for lead_check.py: each broken variant below must be rejected."""
import contextlib
import copy
import io
import lead_check as lc

GOOD_SEEDS, GOOD_BLOCKS = copy.deepcopy(lc.SEEDS), copy.deepcopy(lc.BLOCKS)
GOOD = {name: getattr(lc, name) for name in ("square_through", "profiles", "insert")}


def restore():
    lc.SEEDS, lc.BLOCKS = copy.deepcopy(GOOD_SEEDS), copy.deepcopy(GOOD_BLOCKS)
    for name, f in GOOD.items():
        setattr(lc, name, f)


def rejected(name, fn):
    restore()
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn()
    except (AssertionError, StopIteration, KeyError, ValueError, IndexError) as e:
        print(f"rejected, as it should be: {name}  [{type(e).__name__}]")
        return
    finally:
        restore()
    raise SystemExit(f"NOT REJECTED: {name}")


def c1():
    s = list(lc.SEEDS["sign"][5]); s[9] = "1" if s[9] == "0" else "0"; lc.SEEDS["sign"][5] = "".join(s); lc.part1()


def c2():
    tab = lc.SEEDS["4"]["uniform"][0]; a, b = list(tab)[:2]; tab[a] += tab[b]; del tab[b]; lc.part1()


def c3():
    lc.SEEDS["5"]["basis"][7] = lc.SEEDS["5"]["basis"][8]; lc.part1()


def c4():
    lc.SEEDS["4"]["rows"][0] = next(x for x in range(48) if x not in lc.SEEDS["4"]["rows"]); lc.part1()


def c5():
    def wrong(x, other):
        x0 = 4 * lc.part(x) + ((x % 4) // 2) * 2
        return [x0, 4 * other, x0 + 1, 4 * other + 1]
    lc.square_through = wrong; lc.part2(kmax=6)


def c6():
    t = lc.BLOCKS["tables"]["333"]; code, suf = t[3].split("."); code = code[1] + code[0] + code[2:]; t[3] = code + "." + suf; lc.part3()


def c7():
    t = lc.BLOCKS["tables"]["117"]; code, suf = t[0].split("."); t[0] = code + "." + suf[::-1][0] + suf[1:]
    t[1] = t[1].split(".")[0] + "." + str((int(t[1].split(".")[1][0]) + 1) % 4) + t[1].split(".")[1][1:]; lc.part3()


def c8():
    good = GOOD["profiles"]
    def wrong(a, b, c, L):
        return [(p, u, q) for p, q, u in good(a, b, c, L)]
    lc.profiles = wrong; lc.part4(amax=2, split_limit=0)


def c9():
    cyc = lc.boundary_two(5, 4); cyc[3] = cyc[4]; lc.verify_decomposition((4, 4, 20), 11, cyc, lambda v: v[0])


def c10():
    cyc = lc.boundary_one(4, 2); cyc[0][2], cyc[0][4] = cyc[0][4], cyc[0][2]; lc.verify_decomposition((2, 14, 14), 9, cyc, lambda v: v[0])


def c11():
    A = lc.Assembly(4); A.Y, A.Z = A.Z, A.Y; A.run(58, 60, 66)


def c12():
    A = lc.Assembly(5); A.inv[2][3] += 1; A.run(65, 69, 73)


def c13():
    A = lc.Assembly(4)
    for key in [k for k in A.wit if k[0] == 6][::2]:
        del A.wit[key]
    A.run(58, 58, 232)


def c14():
    A = lc.Assembly(4); E = A.packet(0); e = next(iter(E)); E[e] += 1
    got, _ = A.transfer(E)
    assert all(got[x] == E[x] for x in set(got) | set(E))


for name, fn in [("one sign changed in the array of section 2", c1), ("one walk of a table of 64 replaced by a copy of another", c2),
                 ("two equal walks in the basis of 31", c3), ("one of the 31 rows replaced", c4),
                 ("insertion rule using the same pair of C types for every B type", c5),
                 ("two types swapped in one walk of the table for profile (3,3,3)", c6),
                 ("square assignments changed in the table for profile (1,1,7)", c7),
                 ("profiles with the AC and AB columns exchanged", c8),
                 ("boundary family r = s, t = kr with one cycle repeated", c9),
                 ("boundary family s = t = (2k-1)r with two vertices of a cycle swapped", c10),
                 ("marked walks Y and Z exchanged in section 6", c11),
                 ("one entry of the inverse matrix changed", c12),
                 ("half of the link witnesses at one type removed", c13),
                 ("transfer lemma applied to a vector that is not legal", c14)]:
    rejected(name, fn)
print("ALL 14 BROKEN VARIANTS REJECTED")
