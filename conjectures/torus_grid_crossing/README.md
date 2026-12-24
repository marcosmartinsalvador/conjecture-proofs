# The crossing number of the product of two cycles is (m−2)n (conjecture of Harary, Kainen and Schwenk, 1973)

**Theorem.** For all 3 ≤ m ≤ n, the crossing number of the Cartesian product of the cycles C_m and C_n is (m−2)n: the graph can
be drawn in the plane with (m−2)n crossings, and with no fewer.

**The whole proof is checked in Lean**, the drawing and the lower bound. Harary, Kainen and Schwenk gave the drawing in 1973 and
conjectured that it is best possible. This was known for m ≤ 7, and for n ≥ m(m+1); the smallest open case was C_8 □ C_8. The proof is
one page of counting. It was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "The crossing number of the product of two cycles is (m−2)n", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/torus_grid_crossing>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: cr(C_m □ C_n) = (m−2)n for all 3 ≤ m ≤ n |
| Source | F. Harary, P. C. Kainen and A. J. Schwenk, "Toroidal graphs with arbitrarily high crossing numbers", Nanta Math. 6 (1973), 58–67, as stated by [K. Clancy, M. Haythorpe and A. Newcombe, "A survey of graphs with known or bounded crossing numbers", arXiv:1901.05155](https://arxiv.org/abs/1901.05155), Conjecture 3.1 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 2,500 lines of Lean in 13 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source says |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take m circles and n circles that cross them, as on the surface of a doughnut: this is the graph C_m □ C_n, a grid with m columns and n
rows that closes up in both directions. On the doughnut it can be drawn without crossings. In the plane it cannot. How many crossings are
needed?

There is a natural drawing. Draw the m cycles of length n as concentric circles, join neighbouring circles by n straight paths,
and close each path up by one more edge from the outermost circle to the innermost. Each of these n edges has to cross the m − 2 circles in
between, which makes (m−2)n crossings. In 1973 Harary, Kainen and Schwenk conjectured that no drawing does better if m ≤ n. If the cycles of one of the two
families do not cross each other, this was proved by Salazar (1999) and by Juárez and Salazar (2001). The difficulty is in drawings where they do cross each
other, and might save crossings elsewhere.

The cases m = 3, 4, 5, 6 and 7 were settled one at a time between 1978 and 2004, in papers by many authors. In 2004 Glebsky and Salazar proved the
conjecture for n ≥ m(m+1). The best lower bound known for all large m and n was about 0.8·mn
(Salazar and Ugalde, 2004).

**This page proves the conjecture for every m and n.**

## The statement as printed

The conjecture is from the paper of 1973, whose text could not be opened from the machines used here. It is quoted from the survey of Clancy, Haythorpe and Newcombe
(arXiv:1901.05155v5, December 2021), where □ is the Cartesian product and [66] is the paper of 1973:

> **Conjecture 3.1** (Harary et al., 1973 [66]) For n ≥ m ≥ 3, the following holds: cr(C_m □ C_n) = (m − 2)n.

L. Glebsky and G. Salazar state it in the same way ([arXiv:math/0009230](https://arxiv.org/abs/math/0009230), page 1).

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for all natural numbers m, n with 3 ≤ m ≤ n, (m − 2)·n is the least element of the set of all numbers of crossings of
> admissible drawings of C_m □ C_n.

So there is an admissible drawing with exactly that many crossings, and none has fewer. The graph is Mathlib's `cycleGraph m □ cycleGraph n`. A drawing is
defined as follows.

- **Drawing.** The vertices are different points of the plane. Every edge is a continuous curve that does not meet itself, from one end to the
  other, and passes through no vertex on the way.
- **Admissible.** Two edges have finitely many points in common apart from their ends; at each of them they cross
  transversally, which means that a continuous change of coordinates near the point turns them into the two axes; and no three edges pass through one such point.
- **Number of crossings.** The number of points where two different edges meet, ends not counted. Edges with a common end may cross, and two edges may cross
  more than once; every such crossing is counted.

These definitions, and the form of the claim, are those of the statement of this conjecture proposed for
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/11577) on 23 December 2026 (Apache License 2.0), a statement without a proof.

The proof of the lower bound uses less: it needs only that the curves are continuous, that no edge runs through a vertex, and that no
three edges meet in one point. It counts pairs of edges that meet.

[`Checks.lean`](Checks.lean) proves three small facts that would fail if the definitions were wrong: the two axes cross transversally at the origin, a curve does not cross itself
transversally, and every admissible drawing of K_{3,3} has a crossing.

## Idea of the proof

**Counting copies of K_{3,3}.** The graph K_{3,3} (three houses, three wells) cannot be drawn in the plane without crossings. More exactly, in every drawing
of a subdivision of K_{3,3}, two of its nine paths that have no common end cross. So if one finds many subdivisions of K_{3,3} inside
C_m □ C_n, each of them forces a crossing, and if no pair of edges is used by too many of them, there must be many different
crossings. This is an old idea. The question is which subdivisions to take so that nothing at all is lost.

**The family.** Write (i,j) for the vertex in column i and row j. For 1 ≤ x ≤ m−2 and 2 ≤ y ≤ n−1 take the subdivision with branch vertices

    (0,0), (1,1), (0,y)     and     (0,1), (1,0), (−x,1).

Four of the branch vertices are the corners of one small square of the grid; the other two, (0,y) and (−x,1), run through the rest of the column and of the
row. The nine paths go straight along rows and columns 0, 1, −x and 0, 1, y. Take all these subdivisions, in all mn places of the grid
and in all four reflections, each with the same weight. That makes 4mn(m−2)(n−2) of them.

**The count.** For a pair of edges without a common end, one counts the subdivisions in which the two edges lie on paths without a common end. The count depends only on
the colours of the edges (along a row or along a column) and on their relative position, and in each case it is a sum of a few products. **If m ≤ n, it is never
more than 4m(n−2).** So the number of crossings is at least

```math
\frac{4mn(m-2)(n-2)}{4m(n-2)}=(m-2)\,n .
```

This is where m ≤ n is needed: the largest averages that occur are n(m−2) and m(n−2), and the second is the larger one only if m ≤ n.

The family was found with the help of linear programming, by solving small grids with many kinds of subdivisions and then thinning out the kinds.

The full argument with all the counts is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 24 December 2026 (`tools/check_lean.sh torus_grid_crossing --trusted-ref main --require-sandbox`, about two and a half
minutes), printed:

```
ACCEPTED  slug=torus_grid_crossing  result : Claim  (Claim as defined in conjectures/torus_grid_crossing/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: ab0fafe4b4599c2f   proof sha256: 280709eebf2b4c65   files:Statement Cylinder Curves Kuratowski Count Copy CopyIneq Weights Total Bound Link Upper Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Kuratowski.lean`](Kuratowski.lean) | nine curves that join three points to three points: two without a common end meet | section 2 |
| [`Copy.lean`](Copy.lean), [`CopyIneq.lean`](CopyIneq.lean) | the subdivisions; each has two edges on paths without a common end that meet | sections 2 and 3 |
| [`Count.lean`](Count.lean), [`Total.lean`](Total.lean) | the sums over all subdivisions, by relative position | section 4 |
| [`Weights.lean`](Weights.lean) | no pair is used more than 4m(n−2) times | section 4 |
| [`Bound.lean`](Bound.lean) | the four reflections, and the bound for the number of pairs that meet | section 3 |
| [`Link.lean`](Link.lean) | from drawings to pairs of edges: the lower bound (`torus_lower`) | section 3 |
| [`Cylinder.lean`](Cylinder.lean), [`Curves.lean`](Curves.lean), [`Upper.lean`](Upper.lean) | the drawing with (m−2)n crossings | section 1 |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |
| [`Checks.lean`](Checks.lean) | three small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** No proof for all m and n, no counterexample, and no claim of either that still stands was found anywhere.

**What was searched**, on 22 December 2026 and several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of Harary, Kainen and Schwenk and of Glebsky and Salazar (OpenAlex); arXiv, zbMATH Open and Zenodo, by
  topic and by author;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), among them `1337isnot1337/solved-conjectures` and `hexagonmath.org`;
- the papers of October to December 2026 that came after the proof of the Harary–Hill conjecture on complete graphs, which is a different question;
- general web searches.

**Who calls it open.** The survey quoted above, in its version of December 2021. S. Felsner, K. Knauer, Y. Kogo and B. Miraftab
(["1-Planar Drawings of Products of Cycles"](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2026.31), Graph Drawing 2026) prove it for drawings
with at most one crossing on each edge, and say that in general it is verified only for m ≤ 7 and for n ≥ m(m+1). The Lean statement of
23 December 2026 named above is marked as an open problem.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The conjecture, and the drawing with (m−2)n crossings | Harary, Kainen and Schwenk | 1973 |
| m = 3 | Ringeisen and Beineke | 1978 |
| m = 4 | Beineke and Ringeisen, with cr(C_4 □ C_4) = 8 from Eggleton and Guy (announced 1970) and from Dean and Richter (1995) | 1980, 1995 |
| m = 5 | Richter and Thomassen for C_5 □ C_5; Klešč, Richter and Stobert for all n | 1995, 1996 |
| m = 6 | Anderson, Richter and Rodney for C_6 □ C_6; Richter and Salazar for all n | 1996, 2001 |
| m = 7 | Anderson, Richter and Rodney for C_7 □ C_7; Adamsson and Richter for all n | 1996, 2004 |
| Every m, for n ≥ m(m+1) | Glebsky and Salazar, J. Graph Theory 47, [arXiv:math/0009230](https://arxiv.org/abs/math/0009230) | 2004 |
| At least (m−2)n crossings, if the cycles of one of the two families are pairwise disjoint | Salazar, "Drawings of C_m × C_n with one disjoint family", [J. Combin. Theory Ser. B 76, 129–135](https://doi.org/10.1006/jctb.1998.1890); Juárez and Salazar, part II, [J. Combin. Theory Ser. B 82, 161–165](https://doi.org/10.1006/jctb.2000.2015) | 1999, 2001 |
| At least (0.8 − ε)·mn crossings, for all large m ≤ n | Salazar and Ugalde | 2004 |
| At least (m−2)n crossings, if every edge has at most one crossing | Felsner, Knauer, Kogo and Miraftab, [Graph Drawing 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2026.31) | 2026 |

The list for m ≤ 7 follows the survey; the two papers on disjoint families were seen only in summary. The proof here does not use any of these results.

**Not searched, or not readable:** the paper of 1973 itself, which is known here only through later papers; MathSciNet. A preprint on Zenodo of August 2026 claimed the single case
C_8 □ C_8 and has been withdrawn. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/check_counts.py`](code/check_counts.py): builds the subdivisions on small grids and compares the counts with the formulas of the proof.
  [`code/final_check.cpp`](code/final_check.cpp): a separate program for the same bound (`g++ -O2 -std=c++17 final_check.cpp -o final_check && ./final_check 8 9`).
- [`result.json`](result.json): the data for the front page.
