# Monod's fixed-point property for cones is subexponential growth

**Theorem.** A group G has the fixed-point property for cones if and only if it is subexponential, that is, |Sⁿ|^(1/n) tends to 1 for every finite non-empty S ⊆ G. So no group of exponential growth has the property, and the product of two groups with the property has it.

This answers two problems of Nicolas Monod (2017): to find a finitely generated group of exponential growth with the property (Problem 43), and two groups with the property whose product lacks it (Problem 44). There are none. **The whole theorem is checked in Lean, with no hypotheses.** That subexponential groups have the property was known (Monod 2017); the converse is new. Whether every supramenable group is subexponential (Rosenblatt 1974) stays open. Proved with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check)

**How to cite.** Marcos Martín Salvador, "Monod's fixed-point property for cones is subexponential growth", conjecture-proofs, 2 January 2027, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/cone_fixed_point_growth>.

| | |
|---|---|
| Kind | Full resolution (answered: there is no such group, and no such pair) |
| Outcome | Answered: there are none |
| Source | [N. Monod, "Fixed points in convex cones"](https://arxiv.org/abs/1701.05537), Trans. Amer. Math. Soc. Ser. B 4 (2017), 68–93, Problems 43 and 44 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 1,200 lines of Lean in 9 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by another instance of Claude, which did not write it (2 January 2027) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A group is *amenable* if it has a fair way of averaging: whenever it acts on a compact convex set, some point stays fixed. This is a classical and much used property. Monod asked in 2017 what happens if compact convex sets are replaced by *cones*, which are not bounded. A group has the *fixed-point property for cones* if each of its actions on a cone, under natural conditions, fixes a point other than the tip.

This is much stronger than being amenable. It holds for the groups in which the number of elements that are products of n generators grows more slowly than every exponential function. It fails for every group that contains a free semigroup on two generators. Between the two lie the groups of exponential growth without such a semigroup, and for them the question was open. Monod asked for one that has the property. There is none: exponential growth alone is enough to build a cone without a fixed point.

So the property is now a statement about counting. As the product of two subexponential groups is subexponential, this also settles whether the property passes to products.

**What is not proved.** A group is *supramenable* if none of its non-empty subsets has a paradoxical decomposition. The property for cones implies this, and Monod asks whether the two are the same (Question 46). By the theorem here, that is the same question as Rosenblatt's of 1974, whether every supramenable group is subexponential. It stays open. The theorem here is for groups without a topology; for locally compact groups the question is not answered here.

## The statement as printed

Monod (2017), Section 10.D:

> **Problem 43.** Find a finitely generated group of exponential growth enjoying the fixed-point property for cones.

> **Problem 44.** Exhibit two groups with the fixed-point property for cones such that their product does not have this property.

## What is proved

[`Statement.lean`](Statement.lean) follows Definitions 1, 2 and 4 of the source. `FixedPointPropertyForCones G` says: whenever G acts by continuous linear maps on a Hausdorff locally convex real vector space E and keeps a proper, weakly complete convex cone C, if

- some point x ≠ 0 of C has a bounded orbit, and
- there is a continuous linear form φ such that every continuous linear form λ satisfies ±λ ≤ g₁φ + … + gₙφ on C for some g₁, …, gₙ in G,

then C contains a fixed point other than 0. `Subexponential G` is the definition of Section 8 of the source. `Claim` says that the two are the same for every group, finitely generated or not, and that the property passes to products.

In Lean, a statement about all groups and all spaces speaks about those of one "universe", here the lowest. All finitely generated groups are covered by this. [`Proof.lean`](Proof.lean) proves the same for groups in every universe (`property_iff`), and that the property then holds for cones in every universe (`property_all_universes`).

As a test of the definitions, [`Examples.lean`](Examples.lean) proves that the integers have the property and that the free group on two generators does not.

## Idea of the proof

[`PROOF.md`](PROOF.md) has all details on one page.

**Exponential growth gives a function that is too big for itself.** Let G be generated by a finite symmetric set T, with spheres of size s₀, s₁, s₂, … that grow exponentially. Join each element to one that is closer to 1 by one step; this is a tree. Fix q > 1 below the growth rate. Then sₙ/qⁿ is unbounded, so there are infinitely many *records* n, where sₙ/qⁿ is at least as large as at every smaller radius.

For a record n, give the element x at distance k from 1 the weight

f(x) = qᵏ · (number of descendants of x at distance n from 1) / sₙ.

These weights lie between 0 and 1, because x has at most sₙ₋ₖ such descendants and n is a record. The weight of 1 is 1. And the weights of the children of x add up to q · f(x). Take a limit over the records n: now this holds everywhere.

A child of x is x·t for a generator t. So f can be cut into finitely many pieces, one for each t, and the pieces, each moved by its t, add up to q times f, which is more than f. So no invariant way of integrating gives f a finite value other than 0.

**The cone.** Take the functions that are bounded by finitely many translates of f, and let C be the cone of all positive linear forms on them. The evaluation at 1 has a bounded orbit, f dominates everything, and a fixed point other than 0 would be an invariant integral that gives f a finite positive value. So there is none.

**The other direction** was known. For a subexponential group, average over the balls Tⁿ with weights qⁿ, where q < 1, and let q tend to 1. Weak completeness of the cone makes the limit a point of it.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 2 January 2027, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed:

```
ACCEPTED  slug=cone_fixed_point_growth  result : Claim  (Claim as defined in conjectures/cone_fixed_point_growth/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 295473a9573693cd   proof sha256: 29d8d9a312c1fd77   files:Statement Tree Records Paradox Weak OnlyIf Average If Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

(`REVIEW.md` in the last line is the review file of the repository where the work was done.) The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement, made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Tree.lean`](Tree.lean) | the tree and the number of descendants |
| [`Records.lean`](Records.lean) | exponential growth gives infinitely many records |
| [`Paradox.lean`](Paradox.lean) | the function f and its pieces |
| [`OnlyIf.lean`](OnlyIf.lean) | the cone without a fixed point |
| [`Weak.lean`](Weak.lean) | weak completeness in terms of linear forms |
| [`Average.lean`](Average.lean), [`If.lean`](If.lean) | subexponential groups have the property |
| [`Proof.lean`](Proof.lean) | products, and `theorem result : Claim` |
| [`Examples.lean`](Examples.lean) | the two tests; not part of the claim |

## Is it new?

**Fairly sure.** Searched twice on 2 January 2027: arXiv and other literature databases, the papers and theses that cite the source, the web, GitHub, and the public catalogues of results found by machines. All titles of the last two years that came up were read, and those that could matter were opened. None answers the two problems.

What was known:

- Subexponential groups have the property (J. W. Jenkins 1976, in an equivalent form; Monod 2017, Theorem 8).
- The property implies supramenability (Monod 2017), so it fails for every group that contains a free semigroup on two generators. This settles solvable groups and linear groups.
- For connected locally compact groups, and for elementary amenable discrete groups, the property was known to be the same as subexponential growth, also because of free semigroups (V. Schiavo, [Invariant integrals on topological groups](https://arxiv.org/abs/2011.03211), 2020, and the thesis of the same author, EPFL 2021). Both say that in general the converse is open, "even for discrete groups".
- Monod, [arXiv:2512.13829](https://arxiv.org/abs/2512.13829) (December 2025), proves that a group G has the property if and only if the bounded functions on G have an invariant *conditional mean*, so by the theorem here this too is the same as subexponential growth. He also conjectures that there are supramenable groups without the property. These would be exactly the supramenable groups that are not subexponential.

Two older papers, by Jenkins (1976) and by Rosenblatt (1974), could not be opened and were read only through the papers that describe them. Zenodo's own search did not always answer, so its records were also searched through DataCite. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and the eight other Lean files in the table above.
- [`PROOF.md`](PROOF.md): the written proof, in the order of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
