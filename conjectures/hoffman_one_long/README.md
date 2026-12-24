# Hoffman's packing problem with one longer side, in every dimension

**Theorem.** Let n ≥ 1 and 0 < a ≤ b. Then nⁿ boxes, each with n − 1 sides equal to a and one side equal to b, can be packed in the n-dimensional cube of side (n − 1)a + b, with all sides parallel to the axes.

**The whole proof is checked in Lean.** Hoffman asked in 1978 whether nⁿ boxes with sides a₁, ..., aₙ always fit in the cube of side a₁ + ... + aₙ. For all sides at once this was known only for n = 1, 2, 3 and products of these, so for n = 2ⁱ3ʲ.
The new part here is one family of sides for every other n: 5, 7, 10, 11 and so on. The question itself stays open for all these n.
The proof and the Lean version were made with Claude.

**Read:** [the rule](#the-rule) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Hoffman's packing problem with one longer side, in every dimension", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hoffman_one_long>.

| | |
|---|---|
| Kind | Partial result: all sides equal but one, and that one longer |
| Outcome | Proved for this family of sides, in every dimension |
| Source | D. G. Hoffman, "Packing problems and inequalities", in *The Mathematical Gardner* (1981), as stated in the [Open Problem Garden, "Inequality of the means"](http://www.openproblemgarden.org/op/inequality_of_the_means) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 600 lines of Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

The arithmetic mean of n positive numbers is at least their geometric mean. Written as nⁿ · a₁a₂⋯aₙ ≤ (a₁ + ... + aₙ)ⁿ, this says that nⁿ boxes with sides a₁, ..., aₙ have together at most the volume of a cube of side a₁ + ... + aₙ.
Hoffman asked whether the boxes really fit in that cube. For n = 2 four rectangles go round a small square. For n = 3 it is a well-known wooden puzzle with 27 bricks.
From packings in dimensions m and n one gets a packing in dimension mn. As far as we found, nothing else was known: for n = 5, no packing for any family of sides that are not all equal.

This page gives a packing for every n when n − 1 of the sides are equal and the last one is longer, by any amount.

**What is not proved.** Nothing is claimed for three or more different sides, nor when each of two lengths occurs more than once. One *shorter* side is not covered either: with b < a the same rule still works for n ≤ 5, but for n = 6 two pairs of boxes overlap ([`code/pack.py`](code/pack.py) shows one).

## The rule

Number the axes 0, 1, ..., n − 1, and the boxes by the cells x = (x₀, x₁, ..., xₙ₋₁) with every xᵢ in {0, ..., n − 1}.

1. Give axis i the number qᵢ = n·xᵢ + i. These n numbers are all different.
2. For each axis i count how many of the other numbers are smaller than qᵢ, multiply by n and subtract qᵢ.
3. The box x has its long side b along the axis where the result is least. (Two axes never tie.) Its other sides are a.
4. On every line of n cells in the direction of an axis, the boxes stand one after the other, without gaps, in the order of the cells.

For n = 2 this gives the four rectangles round a small square. For n = 3 the axis of the long side is, with x₀ = 0, 1, 2 from top to bottom and x₁ = 0, 1, 2 from left to right:

| x₂ = 0 | x₂ = 1 | x₂ = 2 |
|---|---|---|
| 0 0 1 | 0 1 2 | 2 2 1 |
| 1 2 2 | 1 0 0 | 2 0 1 |
| 1 2 0 | 2 1 2 | 0 1 0 |

`python3 code/pack.py 5 2 3` prints the 3125 boxes for n = 5, a = 2, b = 3.

## The statement as printed

The question, as in the Open Problem Garden:

> Is is possible to pack nⁿ rectangular n-dimensional boxes each of which has side lengths a₁, a₂, ..., aₙ inside an n-dimensional cube with side length a₁ + a₂ + ... + aₙ?

It is also on [D. Bar-Natan's page on the inequality of the means](https://www.math.toronto.edu/drorbn/projects/ArithGeom/). Hoffman's own chapter of 1981 was not read.

## What is proved

`HoffmanPacking n s` ([`Statement.lean`](Statement.lean)) says that there are nⁿ boxes, each given by its smallest corner and by a permutation of the n sides, that lie in the cube [0, s₁ + ... + sₙ]ⁿ and whose interiors are pairwise disjoint.
`Claim` says that `HoffmanPacking n s` holds for every n when all sides but one are equal to some a > 0 and the remaining one is at least a.

- The boxes have sides parallel to the axes, and each may be turned in its own way, as in the puzzle.
- [`Checks.lean`](Checks.lean) proves that such a packing implies the inequality of the two means for its sides, which is the reason for the question.

## Idea of the proof

For a cell x and a number y between 0 and n², let G(y) = n · (number of qⱼ below y) − y. It goes down by 1 at every step, except just after one of the qⱼ, where it jumps up. So its least value is taken at one of the qᵢ, and that i is the axis of the long side.
All values G(qᵢ) are different, because G(qᵢ) leaves the same remainder as −i when divided by n.

**Every line has exactly one long side along it.** Move x along axis k and keep the other coordinates. Let H be the function G without the point of axis k, and m its least value. Let A be the number with the remainder of −k between m + 1 and m + n.
Then k is the axis of the long side exactly when its point is the first place where H = A. There is always one such place on the line. So every line has length (n − 1)a + b, and all boxes lie in the cube.

**Two boxes never overlap.** Suppose the boxes of two different cells c and v do. On each axis k with c_k < v_k, compare the walls: since b ≥ a, an overlap is possible only if the long box of the k-line through c is at c or before it, and the long box of the k-line through v is at v or after it. When c_k > v_k it is the same with c and v exchanged.

If the long box of a line is at the cell or before it, the least value of G for that cell is at most the number A of the line, and it is taken at q_k or before. If the long box is at the cell or after it, the least value is at least A.

Exchange c and v if necessary, and take among the axes with c_k < v_k the one where q_k of v is largest. Then the facts above give

least G of c ≤ A of c's line ≤ A of v's line ≤ least G of v ≤ least G of c.

So all of these are equal, and k is the axis of the long side of both c and v. The function G of v takes its least value also at the place where the point of axis k was for c. No axis of v has its point there, so one step later G is lower still, a contradiction.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh hoffman_one_long --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=hoffman_one_long  result : Claim  (Claim as defined in conjectures/hoffman_one_long/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: d3b7e6db84f58625   proof sha256: 2e3584ef8e245eab   files:Statement Core Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Core.lean`](Core.lean) | the functions G and H; every line has exactly one long side along it |
| [`Proof.lean`](Proof.lean) | no two boxes overlap, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | a packing implies the inequality of the two means (compiled on its own; the proof does not use it) |

## Is it new?

**Fairly sure.** Nobody was found with a packing for a family of sides that are not all equal in every dimension, nor for n = 5.

**What was searched**, on 24 December 2026, before the work and again after the proof: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo, Hexagon and aiXiv, by the names of the problem and of the objects; GitHub; MathOverflow;
the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.** The packings for n = 2 and 3 and the step from m and n to mn are described on Bar-Natan's page and in the Open Problem Garden, which cites *Winning Ways* by Berlekamp, Conway and Guy. A note by A. Spiridonov, *Hoffman's Packing Puzzle in 3 and 4 Dimensions*, studies n = 3 and 4.

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here, and Hoffman's chapter of 1981. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Core.lean`](Core.lean) and [`Proof.lean`](Proof.lean): the proof. [`Checks.lean`](Checks.lean): a check of the definition.
- [`code/pack.py`](code/pack.py): builds the boxes from the rule and compares every pair, for n up to 5 and six choices of a and b. No two overlap.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
