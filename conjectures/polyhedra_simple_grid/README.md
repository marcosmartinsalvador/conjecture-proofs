# Polyhedra with three faces at each corner fit on a polynomial grid (one case of Ziegler's question)

**Theorem.** There is a constant C such that for every convex polyhedron with n corners, with exactly three faces at each corner, there is a convex polyhedron with the same faces whose corners all have whole-number coordinates between 0 and n^C.

**The whole proof is checked in Lean.** Ziegler asked in 1995 whether this holds for every polyhedron. This page settles one case. The case where all faces are triangles was settled [two days earlier](../steinitz_polynomial_grid/README.md), and the
proof starts from it. For three faces at each corner a power of n was known only if the number of sides of the faces is bounded, or for special families; [Pak](https://hexagonmath.org/abs/2612.06450) named the general case as not covered on 23 December 2026.
**For all other polyhedra Ziegler's question stays open.** The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Polyhedra with three faces at each corner fit on a polynomial grid", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/polyhedra_simple_grid>.

| | |
|---|---|
| Kind | Partial result: polyhedra with exactly three faces at each corner |
| Outcome | Proved: for these polyhedra, whole numbers up to a fixed power of n are enough |
| Source | G. M. Ziegler, *Lectures on Polytopes*, Springer (1995), Problem 4.16; asked again in ["Non-rational configurations, polytopes, and surfaces", arXiv:0710.4453](https://arxiv.org/abs/0710.4453), Math. Intelligencer 30 (2008), last section |
| Machine check | **The whole proof of the theorem above.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem; about 9,300 lines of Lean in 33 files, of which about 7,000 come from the proof for triangular faces. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source asks, for polyhedra with exactly three faces at each corner only |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a convex polyhedron, such as a cube or a dodecahedron, and forget its exact shape: remember only which corners lie on which faces. Can one always build a polyhedron with the same faces and with all corners at whole-number points, and how large do the numbers have to be?
For all polyhedra together the best bound is exponential in the number n of corners. Ziegler asked whether a fixed power of n is enough.

A cube, a dodecahedron and every prism have exactly three faces at each corner. Such polyhedra are called *simple*. They are the mirror image (the *dual*) of the polyhedra with triangular faces: corners and faces change roles. But a whole-number drawing of one does not give a
whole-number drawing of the other. When all faces are triangles, every corner can be moved a little, and so it can be rounded to a whole point. When three faces meet at each corner, it is the *planes* of the faces that can be moved, and each corner is then the point where three
planes meet. That is a fraction, whose denominator depends on the three planes. Multiplying by all denominators at once gives numbers of exponential size. The point of the proof is to choose all planes, one after the other, so that every corner comes out whole.

| Year | Whole numbers up to | For which polyhedra | Who |
|---|---|---|---|
| 2010, 2011 | 2^{O(n)} | all | Buchin and Schulz; Ribó Mor, Rote and Schulz |
| 2016 | a fixed power of n | three faces at each corner, made from a tetrahedron by cutting off corners | Igamberdiev and Schulz |
| 22 December 2026 | a fixed power of n | all faces triangles | [here](../steinitz_polynomial_grid/README.md); then [Pak](https://hexagonmath.org/abs/2612.06450) with O(n^{13.495}) |
| 23 December 2026 | n to a power that grows with d | three faces at each corner, every face with at most d sides | [Pak](https://hexagonmath.org/abs/2612.06450), Corollary 8.1, with a theorem of Igamberdiev and Schulz |
| 24 December 2026 | a fixed power of n | three faces at each corner | here |

**What is not proved.** Polyhedra that have both a corner with four or more faces and a face with four or more sides are not covered, for example a pyramid over a square. For them the question stays open, and this proof does not
apply: there, some corners lie on planes that are already fixed by the others.
The proof makes no attempt at a good power. The one it gives is C = 3360·2^{50052} + 1. This is a constant, as the question asks, but it is far too large to say anything about the right power.

## The statement as printed

From arXiv:0710.4453, last section, "Small coordinates":

> Can every 3-polytope with n vertices be realized with coordinates in {0, 1, 2, . . . , p(n)}, for some polynomial p(n)?

The case of this page is singled out in Pak's paper [hexagon:2612.06450](https://hexagonmath.org/abs/2612.06450), section 8.1, after the bound for faces with at most d sides:

> The dependence on d in this argument prevents a uniform polynomial bound for all simple polytopes.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a natural number C such that, for every n and all points p₁, …, p_n in space that are the corners of a simple polyhedron, there are points q₁, …, q_n with whole-number coordinates between 0 and n^C that are also the corners of a
> simple polyhedron, and a set of indices is the set of corners of a face for the p's exactly if it is one for the q's.

The definitions are:

- a set S of indices is (the set of corners of) a **face** if some linear function has one and the same value at all points of S and a smaller value at all the others. As usual, the empty set, the corners, the edges and the whole set count as faces;
- a **side** is a largest face other than the whole. These are the flat faces of everyday language;
- the points are the **corners of a simple polyhedron** if they do not lie in one plane, each of them alone is a face (so each is really a corner), and each of them lies on exactly three sides.

Reading choices:

- **Same faces.** `Claim` asks for the same faces with the same names of the corners. This gives the same graph.
- **Grid.** The coordinates lie in {0, 1, …, n^C} in all three directions. Since n ≥ 4, every polynomial p(n) is below some n^C, so this is the bound of the question.

[`Checks.lean`](Checks.lean) proves three facts that would fail if the definitions were wrong: `IsFace` is Mathlib's notion of an exposed face of the convex hull, a tetrahedron satisfies the definition of a simple polyhedron, and a pyramid over a square, with four sides at its top, does not.

## Idea of the proof

**Start from the dual.** The faces of the polyhedron are the corners of its dual, which has only triangles. The theorem for triangular faces draws the dual with whole-number corners up to a power of n, and with room to spare. Read each corner of this drawing as the direction of a plane. This gives planes n_f · x = d_f, one for each face f, with
whole numbers n_f of the size of a power of n. All directions and all heights d_f may still be moved a little without changing the shape.

**When is a corner whole?** The corner on the faces f, g, h is given by fractions with denominator D = det(n_f, n_g, n_h). It is whole if d_f, d_g, d_h satisfy a congruence modulo D. If f is the last of the three to be chosen, this is a condition on d_f modulo D.

**One face at a time.** A planar graph can be built up so that each new corner has only a few earlier neighbours, here at most six. So each new face f closes at most six corners, however many sides it has, and d_f must satisfy at most six congruences. If their moduli have no common prime factor, the Chinese remainder theorem gives a solution
of the size of their product, which is again a power of n. The sizes do not pile up, because every d_f is chosen close to a target that was fixed before.

**No common prime factors.** This is the new part, and it has to be arranged when the directions n_f are chosen.

- *Small primes.* Give the faces colours c from 0 to 6, neighbours different, and ask that n_f leaves the same remainders as (1, c, c²) for every small prime. Then D is a product of differences of colours, which divides a fixed number, times a number without small prime factors. The fixed number is
  removed by multiplying everything by it once.
- *Large primes.* The new direction is found by three choices, each of a single whole number. The first two make sure that only a few large primes are dangerous in the third; and each dangerous prime forbids only a few values. So a good value exists below a bound that does not depend on the earlier choices.

"Small" means up to a constant times log n. Then the product of all small primes is still only a power of n.

**The same faces.** At every corner the three planes are independent, and from every corner an edge leaves each of the three planes. That is enough to see that the faces are determined by which corners lie on which planes.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh polyhedra_simple_grid --trusted-ref main --require-sandbox`, a few minutes), printed:

```
ACCEPTED  slug=polyhedra_simple_grid  result : Claim  (Claim as defined in conjectures/polyhedra_simple_grid/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: aed5e4adf68f460c   proof sha256: 6830732ae3166657   files:Statement Checks Arith Vec Heights Sphere Order Three Degree Grow Step Sizes Network Tutte Embed Exact Sectors Tripods Weights Paths Climb Area Lift Round Points Faces Triangles Dual Space Count Convex Euler Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Dual.lean`](Dual.lean) | the sides are the corners of a polyhedron with triangular faces | section 1 |
| [`Faces.lean`](Faces.lean) | the corners on the planes determine all faces | section 2 |
| [`Degree.lean`](Degree.lean) | few earlier neighbours | section 3 |
| [`Arith.lean`](Arith.lean), [`Vec.lean`](Vec.lean) | numbers that avoid large primes; the three choices | section 5 |
| [`Grow.lean`](Grow.lean), [`Step.lean`](Step.lean) | the colours, and one more face at a time | sections 4, 5 |
| [`Heights.lean`](Heights.lean) | the congruences for the heights | section 6 |
| [`Sizes.lean`](Sizes.lean), [`Points.lean`](Points.lean) | all sizes are powers of n; whole points on whole planes | sections 2, 5, 6 |
| [`Checks.lean`](Checks.lean) | tests of the definitions | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |
| [`Triangles.lean`](Triangles.lean) and the other 19 files | the theorem for triangular faces, copied from [its own page](../steinitz_polynomial_grid/README.md#machine-check) | |

## Is it new?

**Fairly sure.** No proof of a polynomial bound for all simple polyhedra was found anywhere, and no claim of one.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Bounds 2^{O(n)} for all polyhedra | K. Buchin and A. Schulz; A. Ribó Mor, G. Rote and A. Schulz | 2010, 2011 |
| A small drawing of a polyhedron with triangles gives one of its dual, if few triangles meet at each corner; and for all duals of stacked polyhedra | A. Igamberdiev and A. Schulz, [arXiv:1402.1660](https://arxiv.org/abs/1402.1660) | 2013, 2016 |
| n^{O(log n)} for triangular faces, from which the proof for triangular faces started | I. Pak, [hexagon:2612.05654](https://hexagonmath.org/abs/2612.05654) | 21 December 2026 |
| **Three faces at each corner, every face with at most d sides**: O_d(n^{1+13.495(3d+9)}) | I. Pak, [hexagon:2612.06450](https://hexagonmath.org/abs/2612.06450), Corollary 8.1 | 23 December 2026 |

**What was searched** on 24 December 2026, before the work and again after the proof was finished: arXiv, OpenAlex, zbMATH, Zenodo, [Hexagon](https://hexagonmath.org), GitHub, and the public registries and catalogues of results found by AI; and general web searches. The search after the proof was made by two sessions, up to 14:12 Spain time; one zbMATH query of the second did not answer. Pak's paper of 23 December was then in its second version, and it is the closest thing found.

**Not searched, or not readable:** Ziegler's book and the chapter "Ten problems in geometry" (2013), whose Problems 4.16 and 3 are quoted from Pak's papers; the journal version of the paper of Igamberdiev and Schulz (the arXiv version is open); MathSciNet. If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`result.json`](result.json): the data for the catalogue.
