# Polyhedral surfaces with n vertices can have genus of order n² (a question of Ziegler, 2004; the record was from 1983)

**Theorem.** For every m ≥ 1 there is a closed connected orientable surface in R³, made of flat triangles and without self-intersections, with
6m vertices and genus (m−1)². No such surface with n vertices has genus above (n−3)(n−4)/12, so the right order of the largest genus is n².

**The whole theorem is checked in Lean.** The best known before was about ⅛·n log₂ n (McMullen, Schulz and Wills 1983), and Ziegler asked whether that is best
possible. The proof starts from an array of triangles that Igor Pak published on 23 December 2026, and joins it into a surface. The exact maximum stays open: this page
puts it between about n²/36 and n²/12, and [a later one](../polyhedral_genus_half/) (1 January 2027) between about n²/24 and n²/12. The proof was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 24 December 2026: [doi:10.5281/zenodo.25605824](https://doi.org/10.5281/zenodo.25605824). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Polyhedral surfaces with n vertices can have genus of order n²", conjecture-proofs, 24 December 2026, [doi:10.5281/zenodo.25605824](https://doi.org/10.5281/zenodo.25605824).

| | |
|---|---|
| Kind | Full answer to the question of the order of growth. The exact maximum stays open |
| Outcome | Answered: the largest genus has order n², not n log n |
| Source | G. M. Ziegler, "Polyhedral surfaces of high genus", [arXiv:math/0412093](https://arxiv.org/abs/math/0412093) (2004), abstract and introduction; the record is from P. McMullen, C. Schulz and J. M. Wills, "Polyhedral 2-manifolds in E³ with unusually large genus", [Israel J. Math. 46 (1983), 127–144](https://doi.org/10.1007/BF02760627) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 2,000 lines of Lean in 8 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source asks, up to the constant |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n points in space and join some of them by flat triangles, so that the triangles close up to a surface like that of a solid body: no boundary, and no two
triangles run through each other. How many holes can the body have? The number of holes is the genus. A tetrahedron has genus 0, a ring has genus 1.

Counting gives a limit. The surface has at most n(n−1)/2 edges, and so genus at most (n−3)(n−4)/12, about n²/12. This is an old bound (Heawood 1890). For surfaces that
need not fit into space, this limit is reached (Ringel and others, 1968). In space, straight edges and flat triangles get into each other's way. In 1983 McMullen, Schulz and Wills built surfaces with genus about
n log n and called it "unusually large"; Ziegler found them again in 2004 in another way. No better ones were known since, and it was open whether better ones exist.

**This page proves that they do, and that n² is the right order.** With 6m points one can reach genus (m−1)²: for example 60 points and genus 81, or 600 points and genus 9801.

## The statement as printed

G. M. Ziegler, "Polyhedral surfaces of high genus", from the abstract:

> For *geometric* (polyhedral) surfaces with n vertices the maximal genus is not known. The current record is g ∼ n log n, due to McMullen, Schulz & Wills (1983).

and at the end of the introduction (page 4):

> And we present a construction for surfaces of genus n log n, which may be considered "high genus" in the category of geometric surfaces, hoping that someone will be able to show that this is good, or
> even best possible, or to improve upon it.

W. Jaco, J. Johnson, J. Spreer and S. Tillmann ([arXiv:1411.6413](https://arxiv.org/abs/1411.6413), section 5.2) ask for the highest genus of a sequence of surfaces with n vertices, and say of genus n^α with 1 < α ≤ 2
that "neither a general obstruction nor any examples are known". The examples here have α = 2.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says two things:

1. for every m ≥ 1 there is a simplicial complex in R³ whose faces form a closed surface with 6m vertices and genus (m−1)²;
2. if the faces of a simplicial complex in R³ form a closed surface with n vertices and genus g, then 12g ≤ (n−3)(n−4).

The words mean the following.

- **Simplicial complex:** Mathlib's `Geometry.SimplicialComplex`. The corners of every triangle are not on a line, and two triangles, edges or points meet only in a common face. So there are no
  self-intersections.
- **Closed surface:** finitely many faces; every face lies in a triangle; every edge lies in exactly two triangles; the triangles around each vertex form one cycle; the surface is connected; and
  the triangles can be directed so that neighbours run through their common edge in opposite directions (orientable).
- **Genus g:** vertices − edges + triangles = 2 − 2g.

Two remarks on the reading. The faces are triangles, while Ziegler also allows other flat convex polygons; cutting these into triangles by diagonals changes neither the vertices nor the genus, so the question is the same. And two
neighbouring triangles may lie in one plane here; if one does not want that, a small move of the vertices removes it and keeps everything else.

**Not in Lean:** other numbers of vertices. A new vertex inside a triangle, joined to its corners, keeps the genus, so for every n ≥ 6 there is a surface with n vertices and genus (⌊n/6⌋−1)².

[`Checks.lean`](Checks.lean) proves two small facts that would fail if the definitions were wrong: the surface of a tetrahedron is a closed surface with 4 vertices and genus 0, and a single triangle is not a closed
surface.

## Idea of the proof

**Pak's array.** I. Pak found n²/12 triangles on n points in space so that any two are disjoint or share one corner
(["Quadratically many almost disjoint triangles in three dimensions"](https://hexagonmath.org/abs/2612.06757), 23 December 2026; the text of the paper says that it was written by ChatGPT-6.3 Astra Pro). There are three rows of points, A, B and C, and for each
j and k one triangle with corners A_{j−k}, B_j and C_k. The points are placed with the help of rapidly growing powers of a number q, so that in every comparison one power beats all others.

**Closing the gaps.** Those triangles do not touch along edges, so they are far from a surface. Here is what is new. Add a second family of triangles A_{j−k−1} B_j C_k. Then every edge B_j C_k lies in exactly two triangles, one of each family, and
nearly every other edge does too. The two families together form a surface with a boundary. Now take a second copy of it, with the same points A and with
the points B and C moved to the next power of q. A few thin triangles A B_j B'_j and A C_k C'_k join the two copies along their boundaries. The result is a closed surface with 6m vertices
and 4m² + 4m triangles, and Euler's formula gives genus (m−1)².

**Why nothing crosses.** In homogeneous coordinates (w, s, x, z), with exponents α = 4i for A, ζ ≡ 2 or 3 modulo 4 for B and B', and ξ ≡ 0 or 1 modulo 4 for C and C', the points are

    A = (0, 0, 1, q^α),   B = (1, −(ζ+1), 0, q^ζ),   C = (1, ξ+1, q^ξ, 0).

If two triangles had a common point outside their common face, there would be two different ways to write it as an average of corners. Compare the coordinates. The first two, w and s, show that one of the corners with
a larger exponent has a weight that is not too small. After one elimination between x and z, that corner stands with a power of q that is larger than all the others, because α + ξ − ζ is always 2 or −2
and so two exponents that could cancel are never equal. For large q this is impossible. The cases are written out in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 24 December 2026 (`tools/check_lean.sh polyhedral_surface_genus --trusted-ref main --require-sandbox`, about one
minute), printed:

```
ACCEPTED  slug=polyhedral_surface_genus  result : Claim  (Claim as defined in conjectures/polyhedral_surface_genus/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 2280227f9da92114   proof sha256: 2633ba234fffec0c   files:Statement Pattern Orient Cross Transfer Place Count Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Pattern.lean`](Pattern.lean) | the list of triangles; two triangles at every edge, one cycle around every vertex, connected | section 2 |
| [`Orient.lean`](Orient.lean) | the directions, and the numbers of vertices and triangles | section 2 |
| [`Cross.lean`](Cross.lean) | the inequalities: weights on two triangles balance only if they are the same | sections 4 to 6 |
| [`Place.lean`](Place.lean) | the points in space, and all pairs of triangles | sections 1, 3 and 7 |
| [`Transfer.lean`](Transfer.lean) | from the list of triangles to a simplicial complex in R³ | section 3 |
| [`Count.lean`](Count.lean) | the upper bound (n−3)(n−4)/12 | section 8 |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |
| [`Checks.lean`](Checks.lean) | two small tests of the definitions; not used in the proof | |

A separate program with exact whole numbers, [`code/surface_check.py`](code/surface_check.py), builds the surfaces with 12, 18, 24 and 30 vertices and compares every pair of triangles. It finds genus 1, 4, 9 and 16, no crossing, and no two
neighbouring triangles in one plane.

## Is it new?

**Fairly sure.** No surface in space with genus above the order n log n, and no proof that there is none, was found anywhere.

**What was searched**, three times on 24 December 2026, the last time just before this page was published:

- the works that cite the paper of 1983, Ziegler's lecture and Károlyi and Solymosi's paper on almost disjoint triangles (OpenAlex); arXiv, zbMATH Open, DataCite and Zenodo, by topic;
- `hexagonmath.org`, where Pak's paper is: the newest papers in combinatorics, metric geometry, topology and computational geometry, and later versions of his paper. It has two versions, both of 23 December, and does not mention surfaces made from its triangles;
- GitHub (code, commits, issues and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches. The newest papers found that mention the question, up to December 2026, still give n log n as the record.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The array of n²/12 triangles that share at most one corner, its coordinates with powers of q, and the way to prove the triangles disjoint | Igor Pak, [hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757) | 23 December 2026 |
| At most (n−3)(n−4)/12, for all triangulated surfaces | Heawood | 1890 |
| That bound, rounded down, is reached if the surface need not fit into space (the Map Color Theorem) | Ringel and others | 1968 |
| Genus about ⅛·n log₂ n in space | McMullen, Schulz and Wills | 1983 |
| The same genus, found in projections of 4-dimensional polytopes; the question quoted above | Ziegler | 2004 |
| Surfaces with genus of order n² made of flat pieces in R⁵ | Rörig and Ziegler, [arXiv:0908.3159](https://arxiv.org/abs/0908.3159) | 2009 |
| The bound (n−3)(n−4)/12 is not reached in space for n = 12 | Schewe, Discrete Comput. Geom. 43, 289–302, as reported in arXiv:1411.6413 | 2010 |

**Not searched, or not readable:** the full text of the paper of 1983, which is known here through Ziegler's; M. W. Schmitt and G. M. Ziegler, "Ten problems in geometry" (2013), which Pak cites on his question; MathSciNet. If you know of earlier
work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/surface_check.py`](code/surface_check.py): the exact test of small cases (`python3 code/surface_check.py 3` for 18 vertices).
- [`result.json`](result.json): the data for the front page.
