# Closed surfaces of flat triangles with n vertices and genus about n²/24 (the constant in a question of Ziegler, 2004)

**Theorem.** For every m ≥ 2 there is a closed connected orientable surface in R³, made of flat triangles and without self-intersections, with
12m vertices and genus 6m(m−1) + 1. No such surface with n vertices has genus above (n−3)(n−4)/12.

**The whole theorem is checked in Lean.** With n = 12m the genus is n²/24 − n/2 + 1. Before, the best known was about n²/36 ([our page of 24 December 2026](../polyhedral_surface_genus/), which starts from triangles found by Igor Pak),
and from 1983 to 2026 about ⅛·n log₂ n (McMullen, Schulz and Wills). The exact maximum stays open: for large n it is now between about n²/24 and n²/12. The proof was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Closed surfaces of flat triangles with n vertices and genus about n²/24", conjecture-proofs, 1 January 2027, https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/polyhedral_genus_half.

| | |
|---|---|
| Kind | Partial: a better lower bound. The exact maximum stays open |
| Outcome | Lower bound |
| Source | G. M. Ziegler, "Polyhedral surfaces of high genus", [arXiv:math/0412093](https://arxiv.org/abs/math/0412093) (2004), abstract and introduction |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (1 January 2027). It says what the source asks, for this lower bound |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n points in space and join some of them by flat triangles, so that the triangles close up to a surface like that of a solid body: no boundary, and no two
triangles run through each other. How many holes can the body have? The number of holes is the genus.

Counting edges gives a limit, (n−3)(n−4)/12, which is about n²/12 (Heawood 1890). Surfaces that need not fit into space reach it. In space, straight edges and flat triangles get into each other's way, and nobody knows how
close to the limit one can come. Until December 2026 the best surfaces had about n log n holes. Then n²/36 was reached, one third of the limit.

**This page reaches one half of the limit**, for large n: 24 points and genus 13 (counting allows 35), 120 points and genus 541 (counting allows 1131), 1200 points and genus 59401 (counting allows 119301).

Not proved: how large the genus can really be. The limit itself is reached for 4 points (the tetrahedron) and for 7 points (Császár's torus of 1949), and it is open whether it is ever reached again in space.

## The statement as printed

G. M. Ziegler, "Polyhedral surfaces of high genus", from the abstract:

> For *geometric* (polyhedral) surfaces with n vertices the maximal genus is not known. The current record is g ∼ n log n, due to McMullen, Schulz & Wills (1983).

and at the end of the introduction (page 4):

> And we present a construction for surfaces of genus n log n, which may be considered "high genus" in the category of geometric surfaces, hoping that someone will be able to show that this is good, or
> even best possible, or to improve upon it.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says two things:

1. for every m ≥ 2 there is a simplicial complex in R³ whose faces form a closed surface with 12m vertices and genus 6m(m−1) + 1;
2. if the faces of a simplicial complex in R³ form a closed surface with n vertices and genus g, then 12g ≤ (n−3)(n−4).

The words mean the following, as on [the earlier page](../polyhedral_surface_genus/#what-is-proved).

- **Simplicial complex:** Mathlib's `Geometry.SimplicialComplex`. The corners of every triangle are not on a line, and two triangles, edges or points meet only in a common face. So there are no
  self-intersections.
- **Closed surface:** finitely many faces; every face lies in a triangle; every edge lies in exactly two triangles; the triangles around each vertex form one cycle; the surface is connected; and
  the triangles can be directed so that neighbours run through their common edge in opposite directions (orientable).
- **Genus g:** vertices − edges + triangles = 2 − 2g.

The faces are triangles, while Ziegler also allows other flat convex polygons. Cutting these into triangles by diagonals changes neither the vertices nor the genus, so the question is the same.

**Not in Lean:** other numbers of vertices. A new vertex inside a triangle, joined to its corners, keeps the genus, so every n ≥ 24 has a surface with genus 6m(m−1) + 1, where m = ⌊n/12⌋.

[`Checks.lean`](Checks.lean) proves two small facts that would fail if the definitions were wrong: the surface of a tetrahedron is a closed surface with 4 vertices and genus 0, and a single triangle is not a closed
surface.

## Idea of the proof

**A sheet.** Take three groups of 4m points, A, B and C, and the triangles A_i B_j C_l with i + j + l = 6m − 1 or 6m. Every edge lies in two of them, except at the ends of the ranges. They form one large sheet with a boundary.

**The skin of the sheet.** Put every point of B and C on one common row and split it into twins X and Y that lie very close together. The sheet then has a front, with triangles A X_j Y_l, and a back, with triangles
A Y_j X_l. In one rule: A_i X_j Y_l with i + j + l = 6m − 1 or 6m, whatever the order of j and l. Four short strips of triangles join front and back along the boundary. The result is a closed surface with 12m vertices, 36m² edges and
24m² triangles, and Euler's formula gives the genus.

**The points.** Each vertex gets a whole number x, and the point

    P(x) = (q^(2L−x) + q^(2x), q^(L+x) + q^(2L−2x), x)

for a large number q. Powers of a large number, one of which always beats all others, were used for this purpose by Igor Pak. Here they give a short rule: for a < b < c < d, the four points P(a), P(b), P(c), P(d) turn to one side if a + b + d > L and
to the other side if a + b + d < L. So questions about space become questions about sums of whole numbers.

**Why nothing crosses.** With the sign rule, an edge and a triangle can only cross in four cases, each described by an order of the five numbers and by which sums lie above or below L. The sums of the triangles of the sheet lie just above or just below L, and the
four cases contradict that. If two triangles had any other common point, an edge of one would run through the other. The cases are written out in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 1 January 2027 (`tools/check_lean.sh polyhedral_genus_half --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=polyhedral_genus_half  result : Claim  (Claim as defined in conjectures/polyhedral_genus_half/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: a24d5c2481895b29   proof sha256: 10a9dc31671130e4   files:Statement Pattern Edges Links Orient Counting Signs Five Key Free Pair Place Transfer Count Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Pattern.lean`](Pattern.lean), [`Edges.lean`](Edges.lean), [`Links.lean`](Links.lean) | the list of triangles; two triangles at every edge, one cycle around every vertex, connected | section 1 |
| [`Orient.lean`](Orient.lean), [`Counting.lean`](Counting.lean) | the directions, and the numbers of vertices and triangles | section 1 |
| [`Signs.lean`](Signs.lean) | the sign rule for four points | section 2 |
| [`Five.lean`](Five.lean), [`Free.lean`](Free.lean) | when an edge and a triangle cross, and that it never happens here | section 3 |
| [`Key.lean`](Key.lean), [`Pair.lean`](Pair.lean), [`Place.lean`](Place.lean) | two triangles meet only in a common face | section 4 |
| [`Transfer.lean`](Transfer.lean) | from the list of triangles to a simplicial complex in R³ | section 4 |
| [`Count.lean`](Count.lean) | the upper bound (n−3)(n−4)/12 | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |
| [`Checks.lean`](Checks.lean) | two small tests of the definitions; not used in the proof | |

A separate program with exact whole numbers, [`code/surface_check.py`](code/surface_check.py), builds the surfaces with 24 and 36 vertices and compares every edge with every triangle. It finds genus 13 and 37, no crossing, and no four
vertices in one plane.

## Is it new?

**Fairly sure.** Nobody was found who had a surface in space with genus above about n²/36.

**What was searched** on 1 January 2027, twice: the newest papers in metric, computational and combinatorial geometry on arXiv and `hexagonmath.org`, later versions of Pak's paper (it has two, both of 23 December, and neither mentions closed surfaces), the works that cite the
paper of 1983, Ziegler's lecture and "Almost disjoint triangles in 3-space" (OpenAlex), Zenodo, DataCite, GitHub, and the public collections of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Of order n² triangles on n points that share at most one corner, with coordinates made of powers of q | Igor Pak, [hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757); the text of the paper says that it was written by ChatGPT-6.3 Astra Pro | 23 December 2026 |
| Genus about n²/36 in space, built on those triangles | [this collection](../polyhedral_surface_genus/) | 24 December 2026 |
| At most (n−3)(n−4)/12, for all triangulated surfaces | Heawood | 1890 |
| Genus about ⅛·n log₂ n in space | McMullen, Schulz and Wills | 1983 |
| The question quoted above | Ziegler | 2004 |

**Not searched, or not readable:** the full text of the paper of 1983, which is known here through Ziegler's; M. W. Schmitt and G. M. Ziegler, "Ten problems in geometry" (2013); MathSciNet. If you know of earlier
work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/surface_check.py`](code/surface_check.py): the exact test of small cases (`python3 code/surface_check.py 3` for 36 vertices).
- [`result.json`](result.json): the data for the catalogue.
