# Every tree can be drawn in linear area

**Theorem.** There is a constant C such that every tree with n vertices has a drawing in which the vertices are different points of an integer
grid of width W and height H with W·H ≤ C·n, every edge is a straight segment, and two edges never meet except at a common vertex.

**The whole proof is checked in Lean.** This answers, with yes, a question that Chan (2018) called "surprisingly still open"; it is also an open problem in the survey of Di Battista and Frati (2014).
Area n is always needed, so the bound is right up to the constant. The bound O(n log n) goes back at least to 1976; the best one before was Chan's, n·2^{O(√(log log n · log log log n))}.
The proof and the Lean version were made with Claude.
The versions of the question with extra conditions on the drawing stay open.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 23 December 2026: [doi:10.5281/zenodo.25572189](https://doi.org/10.5281/zenodo.25572189). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Every tree can be drawn in linear area", conjecture-proofs, 22 December 2026, [doi:10.5281/zenodo.25572189](https://doi.org/10.5281/zenodo.25572189).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Answered: yes, area O(n) is enough for every tree with n vertices |
| Source | [T. M. Chan, "Tree Drawings Revisited", arXiv:1803.07185](https://arxiv.org/abs/1803.07185), SoCG 2018, section 1; [G. Di Battista and F. Frati, "A survey on small-area planar graph drawing", arXiv:1410.1006](https://arxiv.org/abs/1410.1006), 2014, Open problem 5 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem; about 4,000 lines of Lean in 20 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (22 December 2026). It says what the source asks |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Family trees, file systems and charts of companies are all drawn as trees. Suppose the vertices have to sit on the points of a square grid, the edges are straight, and no two edges may cross.
How large a rectangle is needed for a tree with n vertices, in the worst case?

At least n grid points are needed, one for each vertex. A simple method, known since the 1970s, puts any tree into a rectangle about n wide and log n high, so area n·log n is enough.
The question is whether the factor log n can be removed.

The hard trees have vertices with very many neighbours. For a single vertex joined to n − 1 others, the neighbours must be seen from the centre in different
directions, so a good drawing depends on which grid points can be seen from a given one. That is a question about numbers without a common factor. In a general tree, whole subtrees have to be drawn inside the narrow gaps between such directions.

| Year | Area that is enough | For which trees | Who |
|---|---|---|---|
| 1976 | n·log n | all | Shiloach's thesis, the earliest reference that Chan gives |
| 1993 | n | degree at most n^(1−ε), edges may bend | Garg, Goodrich and Tamassia |
| 2003 | n | degree at most n^(1/2−ε) | Garg and Rusu |
| 2018 | n·2^{O(√(log log n · log log log n))} | all | Chan |
| here | n | all | |

The constant that comes out of this proof is enormous and was not computed, so this is an answer about how the area grows, not a practical way to draw trees.

## The statement as printed

From arXiv:1803.07185, section 1, where all drawings are planar and "vertices are mapped to points on an integer grid {1, …, W} × {1, …, H}, and the *area* of the drawing is defined to be the width W times the height H":

> […] the most basic question of determining the worst-case area needed to draw arbitrary trees, without any additional criteria other than being planar and straight-line, is surprisingly still open.

From arXiv:1410.1006, Open problem 5:

> Close the gap between the O(n log n) upper bound and the Ω(n) lower bound for the area requirements of straight-line drawings of trees.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a natural number C such that, for every n and every tree G on n vertices, there are W, H and a map f from the vertices to pairs of integers with W·H ≤ C·n, such that f is a planar straight-line drawing of G on the W × H grid.

The file defines a *planar straight-line drawing on the W × H grid* by three conditions: different vertices go to different points; every point has its first coordinate from 1 to W and its second from 1 to H;
and if two different edges, drawn as segments in the real plane, have a point in common, then this point is the image of a vertex that belongs to both edges.

Reading choices:

- **Trees** are Mathlib's: a graph that is connected and has no cycles. There is no condition on the degrees. The tree has no root and its neighbours have no order, as in the source.
- **Width and height** count grid lines, as in the source, so a single point has area 1.
- **The other direction**, that area n is needed, is clear because the n vertices are different grid points. It is not part of `Claim`.
- **Shape of the grid.** The proof gives a square grid, whose side is at most a constant times √n. `Claim` only speaks of the area.

[`Checks.lean`](Checks.lean) proves two small facts that would fail if the definitions were wrong: in a drawing no vertex lies on an edge that it does not belong to, and a drawing of a path on four vertices in which two edges cross is refused.

**Not treated here:** drawings in which the edges have to go down from a root, or keep a given order of the neighbours, or be horizontal and vertical only. For these Chan's paper and the survey have separate bounds and separate questions.

## Idea of the proof

**Two problems at once.** Choose a root. Give the tree a strip of height h and length l. Two statements are proved together, by induction on the area h·l of the strip: (T) a vertex in the corner of the strip with all its subtrees fits in it; (P) a long path
with small subtrees hanging from it fits, starting at one end of the strip and finishing at the other. Alternating between these two problems is Chan's idea. He does it in rounds, each of which costs a constant factor, and the rounds are the whole gap between his bound and n.

**No rounds.** Here there is only one induction, and the area allowed for a tree of size s is C₀·s·(2 − (C₀·s)^(−0.01)). It is always between C₀·s and 2·C₀·s, but the allowance per vertex is a little smaller for smaller trees. So
each step of the induction may waste a small part, a negative power of the size, of its area. All the waste together adds up to a constant factor.

**One vertex with many subtrees.** Look at the grid from the corner vertex O. If a and b are two grid points such that the triangle Oab contains no other grid point, then an integer change of coordinates turns the cone between the directions of a and b
into a quarter of the plane, with grid points going to grid points and straight lines to straight lines. So one can cut a cone again and again by the rule of Euclid's algorithm, and treat each narrow cone as an ordinary corner of the grid. In this way a big box
becomes a collection of right-angled triangles with legs between D and D^1.05, and nearly nothing is lost.

The largest subtrees are stacked along one side of these triangles, each in its own rectangle, where the induction applies. When the large ones are placed, the triangles that are left over are cut in the same way into smaller triangles,
with D^0.77 in place of D, for the next smaller subtrees, and so on.

**A long path.** Follow from the root always the largest subtree. The other subtrees hanging from this path are drawn from left to right in the strip. Stretches of the path with little hanging from them are drawn as (P) in a narrow strip turned by 90 degrees, from the top of the big strip to its bottom or back.
A vertex with much hanging from it gets its small subtrees by the method above, and its large ones one after the other in the same way as the whole tree. Each time, one row is kept free so that the vertex can see them, and this happens only about log h times inside each other.

The full argument, about three pages, is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 22 December 2026
(`tools/check_lean.sh tree_drawing_area --trusted-ref main --require-sandbox`, about ten minutes), printed:

```
ACCEPTED  slug=tree_drawing_area  result : Claim  (Claim as defined in conjectures/tree_drawing_area/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 03b1dec66d99f330   proof sha256: d3c22bd12bb729ae   files:Statement Checks Defs Geom Trees Graph Glue Tri Path Subdiv BoxTri Stack Greedy Num Scale Star Fill Final Main Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Defs.lean`](Defs.lean), [`Geom.lean`](Geom.lean), [`Glue.lean`](Glue.lean) | drawings of rooted trees, changes of coordinates, putting drawings side by side | section 0 |
| [`Trees.lean`](Trees.lean), [`Graph.lean`](Graph.lean) | rooted trees; a tree as a graph becomes a rooted tree | section 0 |
| [`Num.lean`](Num.lean) | inequalities between powers of a large number | |
| [`Tri.lean`](Tri.lean), [`Subdiv.lean`](Subdiv.lean), [`BoxTri.lean`](BoxTri.lean) | cutting cones, triangles and boxes | section 2 |
| [`Stack.lean`](Stack.lean) | subtrees stacked in one triangle | section 3 |
| [`Greedy.lean`](Greedy.lean), [`Scale.lean`](Scale.lean) | many triangles, all sizes | section 4 |
| [`Star.lean`](Star.lean) | one vertex with small subtrees | section 5 |
| [`Path.lean`](Path.lean), [`Fill.lean`](Fill.lean), [`Final.lean`](Final.lean) | filling a strip along a path | section 6 |
| [`Main.lean`](Main.lean) | the induction on the area | section 1 |
| [`Checks.lean`](Checks.lean) | tests of the definitions | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | section 1 |

## Is it new?

**Fairly sure.** No proof that linear area is enough for all trees, no family of trees that needs more, and no claim of either was found anywhere.

**What was searched** on 22 December 2026, before the proof was started and again after it was accepted:

- the works that cite Chan's paper (OpenAlex and Semantic Scholar), by title, with a search in the full text of six of them. None treats the area of all trees without extra conditions;
- arXiv, zbMATH Open, OpenAlex and Zenodo by the words of the question, and the latest arXiv papers of ten authors in the field, among them Chan, Di Battista, Frati, Patrignani and Biedl;
- the titles of the conference Graph Drawing 2026, and those of Graph Drawing 2024 and 2025 and SoCG 2026 by words;
- Google Scholar, by hand, which gave one more paper to check (see below);
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), and general web searches.

**Who calls it open.** Di Battista and Frati in 2014 and Chan in 2018, in the words quoted above. Chan adds that before his paper no improvement of n·log n was known even for drawings whose edges may bend; the theorem here covers these too, since straight edges are allowed.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Area O(n log n) for all trees | Y. Shiloach, thesis, page 94, as reported by Chan; for binary trees P. Crescenzi, G. Di Battista and A. Piperno | 1976, 1992 |
| Area O(n) for trees whose degrees are not too large | A. Garg, M. T. Goodrich and R. Tamassia; A. Garg and A. Rusu | 1993, 2003 |
| **Drawing the subtrees of one vertex in distorted grids inside narrow sectors, and improving the method for one vertex and the method for all trees by turns**, with area n·2^{O(√(log log n · log log log n))} | T. M. Chan, [arXiv:1803.07185](https://arxiv.org/abs/1803.07185) | 2018 |

What was not found before is how to do this without losing a constant factor in each round: the cutting of cones that loses almost no area (section 2 of [`PROOF.md`](PROOF.md)), the order in which subtrees of all sizes are placed (sections 3 and 4), and the single induction with an allowance that depends on the size.

**Not searched, or not readable:** MathSciNet and DBLP, which do not open from the machines used here; the text of Shiloach's thesis and of the papers of Garg and Rusu, whose bounds are taken from Chan's paper; and
A. Rusu, A. Rusu and Y. Desai, "A Planar Straight-line Grid Drawing Algorithm for General Trees with User-Selected Positioning of Leaves Close to the Root" ([IV 2025, pages 121–126](https://doi.org/10.1109/IV68685.2025.00032)), of which
only the abstract could be read. The abstract names no bound on the area. The linear bound for general trees that A. Rusu lists in his chapter "Tree Drawing Algorithms" of the *Handbook of Graph Drawing and Visualization* (2013, Table 5.3) is for degree at most n^(1/2−ε). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/`](code/): two small programs that were used before the Lean proof was written. [`toy_drawing.py`](code/toy_drawing.py) draws random trees by a version of the method with small numbers and checks exactly that no edges cross
  (`python3 toy_drawing.py 1 hubs 30 200 1200` for seed 1, trees with some vertices of high degree, and three sizes; other kinds of tree are `uniform`, `deep`, `path` and `star`);
  [`subdivision_check.py`](code/subdivision_check.py) measures the area lost when triangles are cut.
- [`result.json`](result.json): the data for the front page.
