# Frankl's conjecture for union-closed families that are large compared with their VC dimension

**Theorem.** There is a constant K such that every finite union-closed family of VC dimension at most d with at least exp(exp(K (d+1) ln(d+2))) sets has an element in more than half of its sets.

**The whole proof is checked in Lean.** This is a partial result on Frankl's union-closed sets conjecture (1979), which asks for one half in every family and stays open. Known before: about 40.43% in every family, and one half when d ≤ 2 (Wu and Peng, December 2026).
The first [companion page](../union_closed_bounded_vc/) has the same for each fixed d, by another proof; here the dimension may grow with the family, and the bound is much smaller. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Frankl's conjecture for union-closed families that are large compared with their VC dimension", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/union_closed_loglog>.

| | |
|---|---|
| Kind | Partial result: the conjecture for all families whose VC dimension is small compared with their size |
| Outcome | Proved for (d+1) ln(d+2) ≤ c · ln ln N |
| Source | P. Frankl (1979), as stated in [H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", arXiv:1309.3297](https://arxiv.org/abs/1309.3297) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 2,800 lines of Lean in 17 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the theorem and the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a collection of sets such that the union of any two of them is again in the collection. Is there always an element that lies in at least half of the sets? Frankl asked this in 1979, and it is still open. In 2022 Gilmer proved with a short argument about entropy that some element lies in at least 1% of the sets. Others soon
raised this to 38.2%, and in December 2026 it stands at about 40.43%.

The VC dimension measures how rich a collection is. It is the largest number d such that some d elements appear in the sets of the collection in all 2^d possible combinations. A collection of N sets has VC dimension at most log₂ N, and for collections with a simple structure it is far smaller.

This page proves the conjecture, with "more than half", for every collection whose VC dimension is small compared with its size. With N for the number of sets, the condition is (d+1) ln(d+2) ≤ c · ln ln N, where c > 0 is a constant that does not depend on anything. So it holds in particular for each fixed d and all large N, which is
the theorem of the [companion page](../union_closed_bounded_vc/). There the bound on N was a tower of three exponentials in d²; here it is two exponentials in d ln d.

**In other words.** The theorem has two other forms, also checked in Lean ([`Checks.lean`](Checks.lean)), with the same bound:

- **Lattices.** Every finite lattice of breadth at most d that is large enough has a join-irreducible element that lies below fewer than half of the elements. Breadth at most d means that among any d+1 elements one lies below the join of some of the others. This holds for example in lattices with no antichain of more than d elements.
- **Picking out elements.** It is enough that there are no d+1 elements such that each of them is the only one of the d+1 in some set of the collection.

**What is not proved.** The conjecture itself. A collection of N sets can have a VC dimension as large as log₂ N, far above the bound here, and about such collections the theorem says nothing. The constant c is tiny (K is about 3.6 million in the Lean proof, and no attempt was made to make it small), so the bound on the size is astronomically large even for d = 3.
Some condition on the size is needed for "more than half": in the family of all subsets of d points every element lies in exactly half of the sets.

## The statement as printed

Bruhn and Schaudt (2013), Section 1:

> **Union-closed sets conjecture.** Any finite union-closed family of sets A ≠ {∅} has an element that is contained in at least half of the member-sets.

The theorem on this page is not asked for in a source; it is a step towards this conjecture.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: there is a real number K such that, for every natural number d, every type α and every finite family F of finite subsets of α, if A ∪ B is in F for all A and B in F, the VC dimension of F is at most d, and F has at least exp(exp(K·((d+1)·ln(d+2)))) members, then some x in α lies in more than half of the members of F.

The VC dimension is Mathlib's `Finset.vcDim`, and ln is Mathlib's natural logarithm `Real.log`. K is one number for all d and all families. [`Checks.lean`](Checks.lean) proves that `Finset.vcDim` is the VC dimension in the usual sense, that families as in the theorem exist for every K and every d ≥ 1, that the theorem of the companion page follows, and the two other forms above.

## Idea of the proof

**Gilmer's step.** Take two independent random members A and B. Their union is again a member, so it cannot have more entropy than ln N, the entropy of one random member. Reveal the elements one at a time. If every element lies in at most half of the members, the union seems to have at least as much entropy as one member, up to a loss.
If the loss is bounded by a number C, the averages contradict each other as soon as ln N is above exp(O(C)). This last part is the same as on the [companion page](../union_closed_bounded_vc/#idea-of-the-proof).

**The loss is O(d ln d).** This is the new part. Let u_i be the chance that a random member contains element i, given its earlier elements, and let w_i be u_i if u_i ≤ 1/2, and 0 otherwise. The loss is at most a constant times the sum of the squares of the mean entropies at each element, which counting patterns (Sauer and Shelah) bounds by O(d ln d), plus the sum
of the squares of the means of √w_i. The second sum is the difficult one: along a chain of sets, for example, each u_i is tiny and there is no bound on the number of elements.

**Blocks.** Suppose that at many elements the chance is about t. Cut the elements, in the order in which they are revealed, into intervals in which the chances add up to λ, and cut each interval into a few blocks. Now look only at which blocks a random member meets. A member seldom meets a block, but where it does, this is a rare event, and a rare event of chance λ carries
entropy λ ln(1/λ). So the pattern of blocks has a large entropy, unless the members meet nearly all the blocks that contain likely elements. Blocks that avoid this can be made from the family itself: since the VC dimension is at most d, the union of 2(d+1) random members contains one more random member with chance at least one half. So the elements outside such a union are often missed all at once.

**Counting.** The patterns of blocks have the same bound on their complexity as the family, so their number is at most a power d+1 of the number of blocks. Making λ smaller raises the entropy per element by the factor ln(1/λ), and the logarithm of the number of patterns by the same factor. The two cancel, and what is left bounds the sum of the chances by O(d ln d), however many elements there are.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh union_closed_loglog --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=union_closed_loglog  result : Claim  (Claim as defined in conjectures/union_closed_loglog/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: a6b3a7b0678ad5b9   proof sha256: 9fdd18163f7f01e9   files:Statement Process Binary Ineq Defs Family End Traces Square Reduce Pattern Interval Blocks Sizes Total Hits Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by
reading [`Statement.lean`](Statement.lean).

| File | What it proves |
|---|---|
| [`Ineq.lean`](Ineq.lean) | the inequality for the loss at one element (section A of the [written proof](PROOF.md)) |
| [`Traces.lean`](Traces.lean), [`Square.lean`](Square.lean) | the count of patterns, and the sum of the squares of the mean entropies (section A) |
| [`Pattern.lean`](Pattern.lean), [`Interval.lean`](Interval.lean), [`Blocks.lean`](Blocks.lean) | the number of patterns of blocks, their entropy, and good blocks (steps B1 to B3) |
| [`Sizes.lean`](Sizes.lean), [`Total.lean`](Total.lean), [`Hits.lean`](Hits.lean) | the two bounds on the sizes, and adding up (steps B4 to B6) |
| [`Process.lean`](Process.lean), [`Binary.lean`](Binary.lean), [`Family.lean`](Family.lean) | entropy by counting, and the entropy of a union |
| [`End.lean`](End.lean) | the last step (section C) |
| [`Defs.lean`](Defs.lean), [`Reduce.lean`](Reduce.lean), [`Proof.lean`](Proof.lean) | the pieces together, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the facts about the statement and its two other forms |

## Is it new?

**Fairly sure.** Nobody was found with this theorem, for sets, for lattices of small breadth, or for graphs with no large induced matching. For VC dimension at most 2 the conjecture was known for families of every size, and this theorem does not contain that.

**What was searched**, on 24 December 2026, before and after the proof: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjecture and of the objects (union-closed, intersection-closed, VC dimension, shattered sets, breadth, width and order dimension of a lattice, induced matchings);
the titles and abstracts of 132 papers of May to December 2026 on union-closed families or by Frankl; GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches. The nearest pages were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| VC dimension at most 2: one half for families of every size, with all cases of equality. For any d: some element in about 1/d of the members | P. Wu and Q. Peng, ["Half-Frequency at VC Dimension Two and Entropy Barriers for Conditional Union Sampling in Union-Closed Families"](https://github.com/zxcipo753/union-closed-vc-two-and-pair-record-entropy-barriers) | December 2026 |
| Lattices of breadth at most 2, of every size | V. Joshi and B. Waphare, "Frankl's Conjecture for a subclass of semimodular lattices", Categ. Gen. Algebr. Struct. Appl. 11, 197–206 | 2019 |
| More than half when a family that shatters m elements has at most 3·2^(m−1) sets, apart from block cubes. The opposite end: few sets for the VC dimension | A. Ryabinky, [Zenodo 22417186](https://zenodo.org/records/22417186) | September 2026 |
| A bound that gives more than half when the mean height of the family is below about 3 ln ln N. Small height is a different condition: with small breadth and many sets there are long chains | D. Ganz, [Hexagon 2612.04713](https://hexagonmath.org/abs/2612.04713) | December 2026 |
| The entropy method | J. Gilmer, [arXiv:2211.09055](https://arxiv.org/abs/2211.09055) | 2022 |
| About 40.43% for every family | B. Dumitru, [Hexagon 2612.04815](https://hexagonmath.org/abs/2612.04815); K. Wang, [Zenodo 25507433](https://zenodo.org/records/25507433) | December 2026 |
| One half for families with at least half of all the subsets of the ground set; the opposite end, since a family of VC dimension d on n elements has only about n^d sets | I. Karpas, [arXiv:1708.01434](https://arxiv.org/abs/1708.01434) | 2017 |
| The form of the conjecture for graphs | H. Bruhn, P. Charbit, O. Schaudt and J. A. Telle, [arXiv:1212.4175](https://arxiv.org/abs/1212.4175) | 2012 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here; the full text of the paper of Joshi and Waphare, of which only the abstract was read; and the PDF files behind the nearest Zenodo records and the Hexagon paper on height, of which only the abstracts were read. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/verify.py`](code/verify.py): a test of the steps of the proof on numbers and on small families.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
