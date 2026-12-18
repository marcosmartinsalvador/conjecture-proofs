"""Write BlockData.lean: the 73 tables of sixteen walks (all positive profiles of sum 9 or 11).

The 38 tables of blocks.json are used as they are. A profile that is not among them is the
decreasing rearrangement of one that is; its table is that one with the three parts renamed
(types, signs, squares and marks all moved the same way), as in PROOF.md, section 8. Each
record is tested here with the same test that the Lean checker `blockOK` applies.
Run: python3 lean_blocks.py   (writes BlockData.lean next to this file)
"""
from itertools import product
from pathlib import Path

from blocks import BLOCKS, setup, table
from verify import labels

if not __debug__:
    raise SystemExit("Assertions required, run without -O")


def tp(a):
    return a // 4


def pair_idx(a, b):
    return (6 - a // 4 - b // 4) % 3


def record(p, q, u):
    prof = (p, q, u)
    name = "%d%d%d" % prof
    if name in BLOCKS["tables"]:
        order, sname = [0, 1, 2], name
    else:
        order = sorted(range(3), key=lambda i: -prof[i])
        sname = "".join(str(prof[i]) for i in order)
    signs, squares = setup(sname)
    lookup = [4 * order[t // 4] + t % 4 for t in range(12)]
    inv = {lookup[t]: t for t in range(12)}
    rows = [sum(1 << a for a in range(12) if signs[inv[b]][inv[a]] == "1") for b in range(12)]
    sq = [None] * 3
    for j in range(3):
        sq[order[j]] = [[lookup[x] for x in w] for w in squares[j]]
    walks, marks = [], []
    for word, mk in table(sname):
        walks.append([lookup[x] for x in word])
        m2 = [None] * 3
        for j in range(3):
            m2[order[j]] = mk[j]
        marks.append(m2)
    return dict(p=p, q=q, u=u, sgn=rows, sq=sq, walks=walks, marks=marks)


def sg(rows, a, b):
    return (rows[a] >> b) & 1


def seq(l, i):
    return l[i % len(l)]


def turn(rows, l):
    return all(tp(seq(l, i)) != tp(seq(l, i + 1)) and
               sg(rows, seq(l, i + 1), seq(l, i)) != sg(rows, seq(l, i + 1), seq(l, i + 2))
               for i in range(len(l)))


def ecnt(l, a, b):
    return sum(1 for i in range(len(l))
               if (seq(l, i), seq(l, i + 1)) in ((a, b), (b, a)))


def block_ok(B):
    rows, sq, walks, marks = B["sgn"], B["sq"], B["walks"], B["marks"]
    P = [B["p"], B["q"], B["u"]]
    ell = sum(P)
    V = 1 if ell == 9 else 2
    ok = len(rows) == 12 and len(sq) == 3 and len(walks) == 16 and len(marks) == 16
    for e in range(3):
        ok &= len(sq[e]) == 4
        for c in range(4):
            s = sq[e][c]
            ok &= len(s) == 4 and turn(rows, s) and all(s.count(x) <= 1 for x in range(12))
            ok &= sum(1 for j in range(16) if marks[j][e] == c) == 4
        for a, b in product(range(12), repeat=2):
            if tp(a) != tp(b):
                ok &= sum(ecnt(sq[e][c], a, b) for c in range(4)) == int(pair_idx(a, b) == e)
    for j in range(16):
        w = walks[j]
        ok &= len(w) == ell and turn(rows, w) and all(w.count(x) <= V for x in range(12))
        for e in range(3):
            ok &= any(x in sq[e][marks[j][e]] for x in w)
    for a, b in product(range(12), repeat=2):
        if tp(a) != tp(b):
            ok &= sum(ecnt(walks[j], a, b) for j in range(16)) == P[pair_idx(a, b)]
    return ok


def lst(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def main():
    profs = [(p, q, u) for p, q, u in product(range(1, 10), repeat=3) if p + q + u in (9, 11)]
    assert len(profs) == 73
    recs = [record(*pr) for pr in profs]
    assert all(block_ok(B) for B in recs)
    sgn0 = recs[0]["sgn"]
    sq0 = recs[0]["sq"]
    assert sq0 == [[list(labels(w)) for w in row] for row in BLOCKS["squares"]]
    for B in recs:
        if B["q"] == 1 or B["u"] == 1:
            assert B["sgn"] == sgn0 and B["sq"] == sq0

    def sqs(sq):
        return "[" + ", ".join("[" + ", ".join(lst(w) for w in row) + "]" for row in sq) + "]"

    out = []
    out.append("import conjectures.tripartite_odd.BlockCheck")
    out.append("")
    out.append("/-!")
    out.append("# The 73 tables of sixteen walks (written by lean_blocks.py from blocks.json)")
    out.append("")
    out.append("One record for every positive profile `p q u` of sum 9 or 11. The 30 profiles with")
    out.append("`q = 1` or `u = 1` share the sign array `sgn0` and the squares `sq0`.")
    out.append("-/")
    out.append("")
    out.append("namespace TripartiteOdd")
    out.append("")
    out.append("/-- The shared sign array. -/")
    out.append("def sgn0 : List ℕ := " + lst(sgn0))
    out.append("")
    out.append("/-- The shared squares. -/")
    out.append("def sq0 : List (List (List Ty)) := " + sqs(sq0))
    out.append("")
    names = []
    for B in recs:
        nm = "blk%d%d%d" % (B["p"], B["q"], B["u"])
        names.append(nm)
        shared = B["sgn"] == sgn0 and B["sq"] == sq0
        out.append("def %s : BlockRec where" % nm)
        out.append("  p := %d" % B["p"])
        out.append("  q := %d" % B["q"])
        out.append("  u := %d" % B["u"])
        out.append("  sgn := " + ("sgn0" if shared else lst(B["sgn"])))
        out.append("  sq := " + ("sq0" if shared else sqs(B["sq"])))
        out.append("  walks := [" + ",\n    ".join(lst(w) for w in B["walks"]) + "]")
        out.append("  marks := [" + ", ".join(lst(m) for m in B["marks"]) + "]")
        out.append("")
    out.append("/-- All 73 tables. -/")
    out.append("def allBlocks : List BlockRec :=\n  [" + ",\n   ".join(
        ", ".join(names[i:i + 8]) for i in range(0, len(names), 8)) + "]")
    out.append("")
    for nm in names:
        out.append("theorem %s_ok : blockOK %s = true := by decide +kernel" % (nm, nm))
    out.append("")
    out.append("/-- Every table passes the test. -/")
    out.append("theorem allBlocks_ok : ∀ B ∈ allBlocks, blockOK B = true := by")
    out.append("  intro B hB")
    out.append("  simp only [allBlocks, List.mem_cons, List.not_mem_nil, or_false] at hB")
    out.append("  rcases hB with " + " | ".join(["rfl"] * len(names)))
    for nm in names:
        out.append("  · exact %s_ok" % nm)
    out.append("")
    out.append("/-- The table of a profile: the one stored for it. -/")
    out.append("def findBlock (p q u : ℕ) : Option BlockRec :=")
    out.append("  allBlocks.find? fun B => B.p == p && B.q == q && B.u == u")
    out.append("")
    out.append("/-- Every positive profile of sum 9 or 11 has a table, and it uses the shared sign")
    out.append("array and squares when `q = 1` or `u = 1`. -/")
    out.append("theorem findBlock_ok :")
    out.append("    ((List.range 10).all fun p => (List.range 10).all fun q => (List.range 10).all fun u =>")
    out.append("      !(decide (0 < p) && decide (0 < q) && decide (0 < u) &&")
    out.append("        (p + q + u == 9 || p + q + u == 11)) ||")
    out.append("      match findBlock p q u with")
    out.append("      | none => false")
    out.append("      | some B => B.p == p && B.q == q && B.u == u &&")
    out.append("          (!(q == 1 || u == 1) || (B.sgn == sgn0 && B.sq == sq0))) = true := by")
    out.append("  decide +kernel")
    out.append("")
    out.append("end TripartiteOdd")
    Path(__file__).with_name("BlockData.lean").write_text("\n".join(out) + "\n")
    print("Wrote BlockData.lean with", len(names), "tables.")


if __name__ == "__main__":
    main()
