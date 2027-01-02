# About n²/6 triangles on n points in space, any two sharing at most a corner (a question of Kalai and of Pak)

**Theorem.** Let T(n) be the largest number of triangles with corners among n points of space such that any two of them are disjoint or meet only in one common corner.
Then n(n − 3)/6 ≤ T(n) ≤ n(n − 1)/6 for every n. So T(n)/n² tends to 1/6.

**The whole theorem is checked in Lean.** New is the lower bound; the upper bound is a well-known count. Kalai posed the problem in 1995. In December 2026 Pak gave the first construction with a constant times n² triangles, ⌊(n² + 3)/12⌋, and asked for the best constant. It is 1/6.
The exact value of T(n) stays open. The proof was found with Claude, which also wrote the Lean version.

**Read:** [idea of the proof](#idea-of-the-proof) · [the proof in short](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 1 January 2027: [doi:10.5281/zenodo.25907939](https://doi.org/10.5281/zenodo.25907939). This page is the current version.

**How to cite.** Marcos Martín Salvador, "About n²/6 triangles on n points in space, any two sharing at most a corner", conjecture-proofs, 1 January 2027, [doi:10.5281/zenodo.25907939](https://doi.org/10.5281/zenodo.25907939).

| | |
|---|---|
| Kind | Full resolution (an answer) |
| Outcome | The best constant is 1/6. The lower bound is new, the upper bound is known |
| Source | I. Pak, "Quadratically many almost disjoint triangles in three dimensions", [hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757) (23 December 2026); G. Károlyi and J. Solymosi, "Almost disjoint triangles in 3-space", [Discrete Comput. Geom. 28 (2002), 577–583](https://doi.org/10.1007/s00454-002-2888-z) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the sources by a separate session that did not write it (1 January 2027) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Put n points in space and hang as many flat triangles on them as you can. Any two triangles may share one corner, but nothing else: no common edge, no crossing, no touching. How many fit?

There is an easy limit. Each triangle uses up three pairs of points, and no pair can be used twice, so there are at most n(n − 1)/6 triangles. It was far from clear that one can come close to this limit, because in space triangles get in each other's way.
For a long time the best construction had about n^(3/2) triangles (Károlyi and Solymosi 2002), and Kalai conjectured that a constant times n² is impossible. In December 2026 Pak disproved that with about n²/12 triangles, and asked what the right constant is.

**This page shows that the easy limit is the truth, up to a term of order n.** For every n there are n points, given by a formula, and at least n(n − 3)/6 triangles on them, so that almost every pair of points is used.

**Not shown here.** The exact value of T(n). Whether *every* pair can be used once n is 13 or more: that is known for 7 and for 9 points (Evans and others 2019), and the construction here leaves some pairs out.
And nothing about the shape of the triangles: in Pak's construction all angles can be made close to 60°, here some triangles are extremely thin.

## The statement as printed

Pak, [hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757), version 2, after Theorem 1.1:

> What is the optimal constant c in the upper bound T(n) ≤ (c + o(1))n²?

T(n) is, in the words of the same paper, "the maximum number of pairwise almost disjoint triangles spanned by n points in R³". Almost disjoint means disjoint or meeting at a single common vertex.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says, for every natural number n:

> 1. there are a set V of n points of space and a family F of pairwise almost disjoint triangles with corners in V such that n(n − 3) ≤ 6·|F|;
> 2. for every set V of n points and every such family F on it, 6·|F| ≤ n(n − 1).

- **A triangle** is a set of three points that do not lie on a line. It is taken closed: the convex hull of its corners.
- **Almost disjoint** means that the two convex hulls do not meet, or that they meet exactly in one point that is a corner of both.
- For n ≤ 3 the first part says nothing (the left side is 0).

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: if T(n) is defined as the largest size of a family, then `Claim` gives T(n)/n² → 1/6; two triangles with a common edge are not almost disjoint; neither are two triangles if a corner of one lies on the other without being a corner of it.

## Idea of the proof

**1. Which triangles.** Number the points 1, …, n and take the triangles {i, j, k} with i + j + k = n + 1 or 2n + 1. Two numbers determine the third, so no two triangles share two corners. Only the pairs in which the third number repeats one of the two are lost, and there are few of them.
Counting gives at least n(n − 3)/6 triangles.

**2. Which points.** Let L = 2n, give the point with number i the odd number x = 2i − 1, and for a large number q (larger than 24L) put it at

```math
P(x)=\bigl(q^{\,2L-x}+q^{\,2x},\;\; q^{\,L+x}+q^{\,2L-2x},\;\; x\bigr).
```

**3. A rule for signs.** Take four of these points with a < b < c < d. Whether they form a left-handed or a right-handed tetrahedron is the sign of a determinant, and because q is large one term decides it. The outcome is a rule with nothing but additions:

- the sign is + if a + b + d > L and a + c + d < 2L;
- the sign is − if a + b + d < L or a + c + d > 2L.

Equality never happens, because a sum of three odd numbers is odd.

**4. No crossings.** Five points in space have one affine relation, and the signs of the four-point determinants say whether the segment of two of them crosses the triangle of the other three. With the rule above this becomes a question about linear inequalities between whole numbers.
It turns out that no segment ever crosses a triangle whose three odd numbers add up to L − 1 or 2L − 1, and these are the triangles of step 1. If two triangles meet where they should not, an affine relation between their five or six corners follows, and it is excluded in the same way.

Powers of a large number q also give Pak his construction; the points and the triangles here are different ones. [`PROOF.md`](PROOF.md) has the proof in short, with the names of the Lean files.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 1 January 2027
(`tools/check_lean.sh almost_disjoint_triangles --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=almost_disjoint_triangles  result : Claim  (Claim as defined in conjectures/almost_disjoint_triangles/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: b5154849aad7d243   proof sha256: d7b6be678ff69642   files:Statement Signs Five Key Pair Count Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

## Is it new?

**Fairly sure.** Nobody was found with a constant above (3 − √5)/8 ≈ 0.095, which Pak mentions without details. The question in this form is only nine days old, so others may be working on it.

**What was searched**, on 1 January 2027, before the proof was written in Lean and again after it: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, by the names of the problem; the titles since 2025 that this returned; papers that cite Károlyi and Solymosi or Evans and others; Pak's own list of papers and Kalai's blog;
general web searches; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The problem | G. Kalai; G. M. Ziegler, independently (both as reported by Pak) | 1995 |
| At least a constant times n^(3/2) triangles | G. Károlyi, J. Solymosi | 2002 |
| T(7) = 7 and T(9) = 12: the Steiner triple systems on 7 and 9 points can be drawn in space | W. Evans, P. Rzążewski, N. Saeedi, C.-S. Shin, A. Wolff, [arXiv:1908.08273](https://arxiv.org/abs/1908.08273) | 2019 |
| At least ⌊(n² + 3)/12⌋ triangles, also with all angles close to 60°; the question answered here | I. Pak, [hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757) | 2026 |
| At most n(n − 1)/6 triangles | well known | |

**Not searched, or not readable:** three queries that Zenodo refused for their number (DataCite, which covers Zenodo, was asked instead); one list of machine-found proofs on GitHub that no longer exists; the paper of 2002 beyond its abstract. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): the proof in short, with the names of the Lean files.
- [`test_points.py`](test_points.py): tests the points and the triangles with exact whole numbers, for n up to 14. Not needed for the proof.
- [`result.json`](result.json): the data for the catalogue.
