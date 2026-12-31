# The dimension of a product of two orders can be almost as small as one factor's

**Theorem.** For every ε > 0 there are finite partial orders P and Q, both of dimension as large as wanted, with dim(P × Q) ≤ (1 + ε) · min(dim P, dim Q).

**Checked in Lean, in full.** Always max(dim P, dim Q) ≤ dim(P × Q) ≤ dim P + dim Q, so the lower bound cannot be improved by any constant factor. This follows up on Zhaochen Dong and Kaiyun Wang (September 2026), who disproved the conjecture of Kelly and Trotter (1982) that dim(P × Q) ≥ dim P + dim Q − 2, with products of dimension at most about 1.774 times that of one factor. They were first with that disproof. It is a partial result: the exact value for given dimensions, and products of an order with itself, stay open. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "The dimension of a product of two orders can be almost as small as one factor's", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/product_dimension>.

| | |
|---|---|
| Kind | Partial result: the trivial lower bound is best possible up to a factor 1 + ε; exact values stay open |
| Outcome | The trivial lower bound is sharp up to a factor 1 + ε |
| Source | [Z. Dong and K. Wang, "The Kelly–Trotter conjecture and dimension of poset products", arXiv:2609.31441 (25 September 2026)](https://arxiv.org/abs/2609.31441), page 2 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A partial order says of some pairs of things which one comes first, and leaves other pairs open. Its dimension is the least number of complete rankings that together say the same: x is below y exactly when every ranking puts x below y. A single ranking has dimension 1. Points in the plane, compared in both coordinates, have dimension 2.

Two orders can be multiplied: the pairs (p, q), where one pair is below another if it is so in both places. Rankings for P and rankings for Q can be combined, so the dimension of the product is at most the sum of the two dimensions. It is never less than the larger of them. Kelly and Trotter conjectured in 1982 that it is always close to the sum: at least the sum minus 2. Dong and Wang disproved this in September 2026.

This page shows that the product can be almost as cheap as one factor alone: there are pairs of orders of large dimension where the second factor costs almost nothing extra.

**What is not proved.** The product is never shown to have exactly the dimension of the larger factor. Trotter's conjecture of 1985, that this can happen for all dimensions m ≤ n, is false for m = n = 3 (Dong and Wang), and the method here always leaves a gap of about twice the square root. The theorem is for two different orders of nearly equal dimension. For products P × P, the constant of Dong and Wang stands.

## The statement as printed

Dong and Wang, page 2, after the two bounds above:

> This raises the question of how large the gap between dim P + dim Q and dim(P × Q) can be.

They answer it with a gap that grows linearly. Here the gap is at least (1 − ε) · min(dim P, dim Q), and it can never be more than min(dim P, dim Q).

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every real ε > 0 and every natural number K there are finite types P and Q with partial orders, both of dimension at least K, with dim(P × Q) ≤ (1 + ε) · min(dim P, dim Q).

- **Dimension** is the least positive number of linear orders whose intersection is the given order, as in the paper.
- **The product** has the usual order: both coordinates at once.
- [`Explicit.lean`](Explicit.lean) has the version with numbers. With D = min(dim P, dim Q) it gives dim(P × Q) ≤ D + O(√D log D).
- [`Checks.lean`](Checks.lean) proves small facts about the definition: every finite order has a dimension, a linear order has dimension 1, two incomparable points force dimension 2, the lower bound max(dim P, dim Q), and that the bound of Kelly and Trotter fails by as much as wanted.

## Idea of the proof

**When a product is cheap.** Suppose P has t rankings such that every pair that is not in order is turned round not once but in at least k of them. And let Q consist of the single points and the k-element subsets of {1, …, t}, ordered by inclusion. Then t rankings are enough for P × Q: the i-th one looks first at whether i lies in q, and only then at the i-th ranking of P. If q does not lie in q′, some i shows it. If it does, fewer than k of the numbers i are spoiled by q′, so one of the k rankings that turn round p and p′ is left.

**An order with many spare turns.** Let P consist of the points and the pairs of a large set V of 0-1 words. Compare words at the first place where they differ, and turn that comparison upside down according to a code: a family of subsets of {1, …, t}, any two of which show all four patterns at least k times. So every point is above any two others at least k times. Such codes can have almost 2^t members.

**Both dimensions are large.** If P has dimension d, then V has at most 2^(2^d) elements, which gives d close to t. For Q it is a theorem of Dushnik (1950), proved here in a short way. With k about 2√t both are t up to lower-order terms.

[`PROOF.md`](PROOF.md) has the steps with their numbers.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh product_dimension --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=product_dimension  result : Claim  (Claim as defined in conjectures/product_dimension/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 9f4729bfd3e0f955   proof sha256: a956e46b46570065   files:Statement Basic LowerQ PairsP Code Explicit Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nothing nearer than the paper of Dong and Wang was found. Their constant, at most about 1.774 for a product P × P, was the best known.

**What was searched**, on 30 December 2026 and again on 31 December by the session that reviewed it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo, Hexagon and GitHub, under the names of the problem (Kelly–Trotter conjecture, dimension of products of posets, order dimension of Cartesian products), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| dim(P × Q) can be smaller than dim P + dim Q; the conjecture that it is at least the sum minus 2 | D. Kelly, W. T. Trotter | 1982 |
| The conjecture that for all m ≤ n the product can have dimension n | W. T. Trotter, Discrete Math. 53 | 1985 |
| The dimension of the order of points and k-element sets | B. Dushnik | 1950 |
| That for m = n = 3 the product has dimension at least 4 | Z. Dong, K. Wang, [arXiv:2608.14434](https://arxiv.org/abs/2608.14434) | August 2026 |
| The conjecture of 1982 is false: products P × P of dimension at most about 1.774 · dim P, and an order of every dimension d ≥ 8 with which every P of dimension at least 3 breaks it | Z. Dong, K. Wang, [arXiv:2609.31441](https://arxiv.org/abs/2609.31441) | September 2026 |

G. M. Bergman's page on products of posets says (30 October 2026) that examples have been found that fail the 1982 bound by arbitrarily large amounts. The only ones that could be read are those of Dong and Wang, so others may exist that are not public.

**Not searched, or not readable:** MathSciNet; one catalogue on GitHub that no longer exists (aadrianvv/kiwi-math-slopdrop). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): facts about the definitions, not used by the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
