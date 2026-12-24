# Triangulated polyhedra fit on a polynomial grid

**Theorem.** There is a constant C such that for every convex polyhedron with n corners, all of whose faces are triangles, there is a convex polyhedron with the same faces whose corners all
have whole-number coordinates between 0 and n^C.

**The whole proof is checked in Lean**, with C = 2281. This proves a conjecture of Pak and Wilson (2017), the case of triangular faces of Ziegler's Problem 4.16 (1995).
The best bound before was n^{O(log n)}, by [Igor Pak](https://hexagonmath.org/abs/2612.05654), published one day before this proof was found. His paper shows how to get the polyhedron from a good flat drawing, and
says exactly what was still missing; this work started from it and supplies that step.
**Since then**, on 23 December 2026, [Pak](https://hexagonmath.org/abs/2612.06450) has built on this proof and announced a far smaller grid, of side O(n^{13.495}).
For polyhedra with exactly three faces at each corner see [this page](../polyhedra_simple_grid/README.md); for all others the question stays open. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 23 December 2026: [doi:10.5281/zenodo.25568161](https://doi.org/10.5281/zenodo.25568161). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Triangulated polyhedra fit on a polynomial grid", conjecture-proofs, 22 December 2026, [doi:10.5281/zenodo.25568161](https://doi.org/10.5281/zenodo.25568161).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: whole numbers up to a fixed power of n are enough |
| Source | [I. Pak and S. Wilson, "A quantitative Steinitz theorem for plane triangulations", arXiv:1311.0558](https://arxiv.org/abs/1311.0558) (2013), section 6.1; published as "Skyscraper polytopes and realizations of plane triangulations", J. Combin. Theory Ser. B 127 (2017), 82–110 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem; about 7,300 lines of Lean in 22 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (22 December 2026). It says what the source asks, for polyhedra whose faces are all triangles |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a convex polyhedron, such as an octahedron or an icosahedron, and forget its exact shape: remember only which corners lie on which faces. Can one always build a polyhedron with the same faces and with all corners at
whole-number points? For polyhedra with triangular faces this is easy: move the corners a tiny bit to fractions, and multiply by the common denominator. The question is how large the numbers have to be.

Moving the corners "a tiny bit" can be very tiny. A polyhedron with many corners can have some faces that are extremely small or extremely flat, and then the numbers become huge. For a long time the best general bound was exponential in the number n
of corners. Pak and Wilson conjectured that for triangular faces a fixed power of n is enough. That is what is proved here.

| Year | Whole numbers up to | For which polyhedra | Who |
|---|---|---|---|
| 1994 | n^{O(n³)} | all | Onn and Sturmfels |
| 1996 | 2^{O(n²)} | all | Richter-Gebert |
| 2010, 2011 | 2^{O(n)} | all | Buchin and Schulz; Ribó Mor, Rote and Schulz |
| 2017 | a fixed power of n in two of the three directions, up to n^{O(n)} in the third | triangular faces | Pak and Wilson |
| 2017 | a fixed power of n | stacked: built by gluing tetrahedra on faces | Demaine and Schulz |
| 21 December 2026 | n^{O(log n)} | triangular faces | [Pak](https://hexagonmath.org/abs/2612.05654) |
| 22 December 2026 | a fixed power of n (n^{2281}) | triangular faces | here |
| 23 December 2026 | O(n^{13.495}) | triangular faces | [Pak](https://hexagonmath.org/abs/2612.06450), building on this proof |

Up to 21 December 2026 the table follows the introduction of Pak's first paper of 2026.

**What is not proved.** The power 2281 is what comes out of a proof that never tries to save. It says nothing about the right power; [Pak's later paper](#what-came-after) has much better bounds. In the tests with up to 121 corners the smallest face of the flat drawing was at least n^{−3.5},
so the truth for this method is far smaller. And nothing is said here about polyhedra with faces that are not triangles; those with exactly three faces at each corner have [their own page](../polyhedra_simple_grid/README.md).

## The statement as printed

From arXiv:1311.0558, section 6.1, where "the answer" is the smallest size of a grid that is enough:

> If anything, all the evidence suggests that the answer may be either polynomial or near-polynomial. […] In any event, we conjecture that for triangulations a polynomial size grid is sufficient indeed.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a natural number C such that, for every n and all points p₁, …, p_n in space that are the corners of a triangulated polyhedron, there are points q₁, …, q_n with whole-number coordinates between 0 and n^C that are also the corners of a
> triangulated polyhedron, and a set of indices is the set of corners of a face for the p's exactly if it is one for the q's.

The two definitions are:

- a set S of indices is (the set of corners of) a **face** if some linear function has one and the same value at all points of S and a smaller value at all the others. As usual, the empty set and the whole set count as faces;
- the points are the **corners of a triangulated polyhedron** if they do not lie in one plane, each of them alone is a face (so each is really a corner), and every face other than the whole has at most three corners.

Reading choices:

- **Polyhedra or graphs.** The source speaks of plane triangulations. By Steinitz's theorem (1922) these are exactly the graphs of the polyhedra in `Claim`, so the two forms say the same. `Claim` starts from a polyhedron and does not use or prove Steinitz's theorem.
- **Same faces.** `Claim` asks for the same faces with the same names of the corners. This gives the same graph.
- **Grid.** The coordinates lie in {0, 1, …, n^C} in all three directions.

[`Checks.lean`](Checks.lean) proves two facts that would fail if the definitions were wrong: `IsFace` is Mathlib's notion of an exposed face of the convex hull, and a tetrahedron satisfies the definition of a triangulated polyhedron.

## Idea of the proof

**From space to a flat drawing** (known). Look at the polyhedron through one of its faces: the other corners and edges give a drawing of a triangle cut into smaller triangles. In the other direction, give each edge a positive weight and
put each inner corner at the weighted mean of its neighbours. By a theorem of Tutte this is a drawing in which no triangle is turned over, and by an old idea of Maxwell it can be lifted to a convex surface in space. If the weights lie between 1 and a power of n, and
**every small triangle has area at least 1 over a power of n**, then the lifted surface has room to spare, and its corners can be rounded to whole numbers. This part, with exact bounds, is in Pak's paper. So the only question is how to choose the weights.

**Why it is hard.** With equal weights the smallest triangle can be exponentially small. Pak builds the drawing in about log n rounds and loses a factor of about n² in the smallest area in every round. That gives n^{O(log n)}. He says that a construction without this cumulative loss would settle the conjecture.

**Tripods.** Order the corners in three ways, one for each corner of the outer triangle (these orders are known from the theory of Schnyder woods). They give, from every inner corner, three paths to the three outer corners that do not meet again. The three paths together are a *tripod*. It cuts the picture into three sectors. The corner can be chosen so that,
after a few such cuts, all pieces have at most half the size. Cut each piece again in the same way, and so on: after about log n rounds everything is cut up, and each inner corner lies on exactly one tripod.

**The weights.** Each tripod Q gets a mass m(Q): it counts the corners and edges on it, together with the masses of all later tripods that end on it. An edge of Q between two corners with masses a and b gets weight m(Q)²/(a + b), and the other edges get weight 1. So a tripod is stiff compared with everything that hangs on it. The masses
are at most a constant times n·3^{number of rounds}, and this is a power of n.

**Each round costs only a constant.** Take any small triangle. Its corners move along their tripods to three different ends of these, then along the tripods of the round before, and so on, until they reach the three outer corners. Make the edges on these paths rigid, one after the other. An inequality for electrical networks says how much the area
of the triangle can grow in one step. The product of these factors over one tripod is at most a constant times m(Q)/m(x), where x is a corner of the triangle in this round. This is not a constant, but the next place of x has mass at least m(Q). So the fractions cancel from one round to the next, and in total only a constant factor per round is left, times one
power of n. At the end the small triangle has become the outer one. So its area was at least 1 over a power of n.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 22 December 2026
(`tools/check_lean.sh steinitz_polynomial_grid --trusted-ref main --require-sandbox`, a few minutes), printed:

```
ACCEPTED  slug=steinitz_polynomial_grid  result : Claim  (Claim as defined in conjectures/steinitz_polynomial_grid/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 4c34addc303f569f   proof sha256: 4691fe357499debc   files:Statement Checks Sphere Order Network Tutte Embed Exact Three Sectors Tripods Weights Paths Climb Area Lift Round Space Count Convex Euler Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Sphere.lean`](Sphere.lean) | patterns of triangles on a sphere; counting middle corners | section 1 |
| [`Order.lean`](Order.lean), [`Three.lean`](Three.lean) | a good order of the corners; the three orders | sections 2, 3 |
| [`Sectors.lean`](Sectors.lean) | the three paths and the sectors | section 4 |
| [`Tripods.lean`](Tripods.lean) | the tripods, in at most 4·log₂ n + 4 rounds | section 5 |
| [`Weights.lean`](Weights.lean) | masses and weights | section 6 |
| [`Network.lean`](Network.lean), [`Tutte.lean`](Tutte.lean) | weighted means, the inequality for one edge, no triangle is turned over | sections 7.1, 7.2 |
| [`Paths.lean`](Paths.lean), [`Climb.lean`](Climb.lean), [`Area.lean`](Area.lean) | no small triangle: weights in [1, n⁷⁰], areas at least n⁻¹⁰²⁶ | sections 5, 7.3 |
| [`Exact.lean`](Exact.lean), [`Embed.lean`](Embed.lean), [`Lift.lean`](Lift.lean) | the lifted surface is convex, with room to spare | sections 8.1 to 8.4 |
| [`Round.lean`](Round.lean) | whole numbers | section 8 |
| [`Space.lean`](Space.lean) | the triangles determine all faces | section 8.5 |
| [`Count.lean`](Count.lean), [`Convex.lean`](Convex.lean), [`Euler.lean`](Euler.lean) | a polyhedron with triangular faces is a pattern of triangles on a sphere | section 1 |
| [`Checks.lean`](Checks.lean) | tests of the definitions | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |

## Is it new?

**Fairly sure.** No proof of a polynomial bound for all triangulated polyhedra was found anywhere, and no claim of one.

**The closest earlier work is one day older, and this proof builds on it.** I. Pak, "Integer realizations of triangulations on a quasipolynomial grid",
[hexagon:2612.05654](https://hexagonmath.org/abs/2612.05654), 21 December 2026, proves the bound n^{O(log n)} for all triangulations. The paper says that, except for mild editing by the author, it was fully written by ChatGPT-6 Pro. From it come:

- the plan: a weighted Tutte drawing with weights up to a power of n and no small face, then lifting and rounding, with bounds for both (Lemma 5.1 there);
- the exact place where the power is lost, and the remark that a construction with "polynomially bounded conductances and minimum facial area at least n^{−O(1)} would give a polynomial integer realization" (section 6.1 there);
- the idea of working in about log n rounds, which goes back to Das and Goodrich (1997).

What was not found before is how to choose the weights: the tripods, their masses, and the argument by which the losses of different rounds cancel (sections 5 to 7 of [`PROOF.md`](PROOF.md)). The lifting and rounding were proved again for the Lean version, by a route of their own.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Weighted means give a drawing without overlaps | W. T. Tutte | 1963 |
| Lifting a flat drawing in balance to a convex surface | J. C. Maxwell; L. Cremona | 19th century |
| Three orders of the corners of a triangulation, and the three paths | W. Schnyder | 1989, 1990 |
| Bounds 2^{O(n)} for all polyhedra | K. Buchin and A. Schulz; A. Ribó Mor, G. Rote and A. Schulz | 2010, 2011 |
| A fixed power of n for stacked polytopes | E. D. Demaine and A. Schulz | 2017 |
| The conjecture; two of the three directions | I. Pak and S. Wilson, [arXiv:1311.0558](https://arxiv.org/abs/1311.0558) | 2013, 2017 |
| **n^{O(log n)} for all triangulations** | I. Pak, [hexagon:2612.05654](https://hexagonmath.org/abs/2612.05654) | 21 December 2026 |

**What was searched** on 22 December 2026: arXiv, OpenAlex, zbMATH, Zenodo, [Hexagon](https://hexagonmath.org), GitHub (code, issues, commits and repositories), and the public registries and catalogues of results found by AI, with all of them answering; Google Scholar; and general web searches, by three sessions. The last search was made at 19:48 Spain time, just before this page went up. Pak's paper of 21 December was then
still in its first version, and it is the closest thing found. [Lecture notes from 2018](https://pillowmath.github.io/Math%20206A/Lec22.pdf) of a course by Pak print a bound n^{10000} in the form of a theorem, but say in a footnote that the proof does not work and that it is a conjecture.

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here; Ziegler's book, whose Problem 4.16 is quoted from Pak's papers; the publisher's copy of the paper of Pak and Wilson (the arXiv version was read, and so was the version with the journal title on [Pak's page](https://math.ucla.edu/~pak/papers/Steinitz7.pdf); both have the conjecture, in the same words, in section 6.1). If you know of earlier work, please
[open an issue](../../README.md#corrections).

### What came after

I. Pak, "Integer realizations of triangulations on a polynomial grid", [hexagon:2612.06450](https://hexagonmath.org/abs/2612.06450). Its first version was posted on 23 December 2026, the day after this page, and it cites this page. It uses the tripods and the masses from
here, with its own way to cut the picture, its own estimates of the areas and its own rounding. For polyhedra with triangular faces it gives:

- a cube of side O(n^{13.495}) that is always enough (n^{14.2} in the first version);
- examples for which the side must be at least of order n^{3/2}. So the right power lies between 1.5 and 13.495.

About who did what it says: "The construction by tripods and recursive assignment of masses originate in the AI-generated proof posted by Marcos Martín Salvador [MS26], building on [Pak26]." Its own note says that ChatGPT-6.3 Astra Pro prepared the
draft from the proof on this page, and that its new bounds have not been formally verified. They were not checked here either. It also says that polyhedra with larger faces stay open.

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/`](code/): the programs that tested the method before the Lean proof was written. [`final_test.py`](code/final_test.py) builds the tripods and the weights for given families of triangulations, checks every claim about them, and prints the smallest face as a power of n
  (`python3 final_test.py flip 5,8,12,20 0 40` for 160 random triangulations; it needs `python-flint` and `mpmath`). The other three files hold functions that it uses.
- [`result.json`](result.json): the data for the front page.
