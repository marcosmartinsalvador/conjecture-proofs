# Frankl's conjecture for large union-closed families of bounded VC dimension

**Theorem.** For every d there is a number N₀(d) such that every finite union-closed family of at least N₀(d) sets with VC dimension at most d has an element in more than half of its sets.

**The whole proof is checked in Lean.** This is a partial result on Frankl's union-closed sets conjecture (1979), which asks for one half in every family and stays open. For each d it leaves only the families with fewer than N₀(d) sets. Known before: about 40.43% in every family, and one half when d ≤ 2 (Wu and Peng, December 2026).
A [newer page](../union_closed_loglog/) contains this theorem, by another proof: there d may grow slowly with the family, and the bound on its size is much smaller. A [third page](../union_closed_vc_dimension/) has a slightly smaller share with an explicit bound. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Frankl's conjecture for large union-closed families of bounded VC dimension", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/union_closed_bounded_vc>.

| | |
|---|---|
| Kind | Partial result: the conjecture for each bound on the VC dimension, with at most finitely many exceptions |
| Outcome | Proved for bounded VC dimension and large families |
| Source | P. Frankl (1979), as stated in [H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", arXiv:1309.3297](https://arxiv.org/abs/1309.3297) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 2,300 lines of Lean in 15 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the theorem and the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a collection of sets such that the union of any two of them is again in the collection. Is there always an element that lies in at least half of the sets? Frankl asked this in 1979, and it is still open. In 2022 Gilmer proved with a short argument about entropy that some element lies in at least 1% of the sets. Others soon
raised this to 38.2%, and in December 2026 it stands at about 40.43%.

The VC dimension measures how rich a collection is. It is the largest number d such that some d elements appear in the sets of the collection in all 2^d possible combinations. Collections with a simple structure have a small VC dimension, however many sets they have.

The [companion page](../union_closed_vc_dimension/) shows that for a fixed VC dimension the share is almost one half when the collection is large. This page removes the "almost": as soon as the collection is large enough, some element lies in more than half of the sets. So for each d a counterexample to the conjecture with VC dimension d would have fewer than N₀(d) sets,
and up to renaming the elements, and leaving out elements that lie in the same sets, there are only finitely many such collections.

**In other words.** The theorem has two other forms, also checked in Lean ([`Checks.lean`](Checks.lean)):

- **Lattices.** For every d, every finite lattice of breadth at most d with enough elements has a join-irreducible element that lies below fewer than half of the elements. Breadth at most d means that among any d+1 elements one lies below the join of some of the others. This holds for example in lattices with no antichain of more than d elements.
- **Picking out elements.** It is enough that there are no d+1 elements such that each of them is the only one of the d+1 in some set of the collection.

**What is not proved.** The conjecture itself, for any d ≥ 3: the families with fewer than N₀(d) sets remain. The number N₀(d) that the proof gives is exp(8(C+1)·exp(4(C+1))) with C = 2^O(d²), a tower of three exponentials; the [newer page](../union_closed_loglog/) has two exponentials in d ln d. Both are far too large for a computer search. Some condition on the size is needed for "more than half": in the family of all subsets of d points every element lies in exactly half of the sets.

## The statement as printed

Bruhn and Schaudt (2013), Section 1:

> **Union-closed sets conjecture.** Any finite union-closed family of sets A ≠ {∅} has an element that is contained in at least half of the member-sets.

The theorem on this page is not asked for in a source; it is a step towards this conjecture.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every natural number d there is a natural number N₀ such that, for every type α and every finite family F of finite subsets of α, if A ∪ B is in F for all A and B in F, the VC dimension of F is at most d, and F has at least N₀ members, then some x in α lies in more than half of the members of F.

The VC dimension is Mathlib's `Finset.vcDim`. N₀ depends on d only, not on the number of elements. [`Checks.lean`](Checks.lean) proves that `Finset.vcDim` is the VC dimension in the usual sense, and the two other forms above.

This is not true for the cheap reason that some element is in nearly all sets: the companion page lists families of VC dimension 3, as large as one likes, in which no element is in more than 5/6 of the sets.

## Idea of the proof

**Gilmer's step.** Take two independent random members A and B. Their union is again a member, so it cannot have more entropy than ln N, the entropy of one random member. Reveal the elements one at a time. If every element lies in at most half of the members, the union seems to have at least as much entropy as one member, up to a loss.
If the loss is bounded, this is almost a contradiction, and it can be made into one (see the last step).

**The loss lemma.** This is the new part, and it is about any family, closed under unions or not. Reveal a random member one element at a time, and let α_i be the chance of the less likely answer at element i, given the answers before. Let c_i be the mean of √α_i. The entropy lost in a union is at most a constant times the sum of the c_i². The lemma says that this sum is at most a constant C_d
that depends only on the VC dimension, for every probability on the family and every order of the elements.

**Why the lemma holds.** Choose the probability that makes the sum largest. Now fix the first few answers. Removing all members with these answers cannot make the sum larger than its maximum allows, and this forces the members with these answers to look, from there on, almost like the whole family, unless the answers were very unlikely ones.
So if the sum is large, all likely enough beginnings have a common element at which both answers are still likely enough. Choose it, continue from both answers, and repeat. After d+1 rounds there are d+1 elements with all combinations of answers, which the VC dimension forbids.

**The last step.** Suppose that every element lies in at most half of the members. With a bounded loss, the union of two random members is spread over a fixed positive share of all members. Those members miss fewer elements than usual, when each element is counted by its entropy. Applying the entropy bound once more to the other members shows that they cannot make up for this.
For large N the averages contradict each other.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh union_closed_bounded_vc --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=union_closed_bounded_vc  result : Claim  (Claim as defined in conjectures/union_closed_bounded_vc/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 8d14564df2fa7fed   proof sha256: 8d48419defb184c9   files:Statement Process Binary Ineq Defs Family End Reduce LReal LMass LMax LRound LCommon Loss Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by
reading [`Statement.lean`](Statement.lean).

| File | What it proves |
|---|---|
| [`LReal.lean`](LReal.lean), [`LMass.lean`](LMass.lean) | the facts on one split, and weights on a family revealed one element at a time (section 1 of the [written proof](PROOF.md), step 1) |
| [`LMax.lean`](LMax.lean), [`LRound.lean`](LRound.lean) | the law with the largest sum, and "a cheap cell looks like the whole family" (step 2) |
| [`LCommon.lean`](LCommon.lean), [`Loss.lean`](Loss.lean) | the common element, the rounds, and the loss lemma (steps 3 to 5) |
| [`Ineq.lean`](Ineq.lean) | the inequality for the loss at one element (section 2) |
| [`Process.lean`](Process.lean), [`Binary.lean`](Binary.lean), [`Family.lean`](Family.lean) | entropy by counting, and the entropy of a union (section 2) |
| [`End.lean`](End.lean) | the last step (section 3) |
| [`Defs.lean`](Defs.lean), [`Reduce.lean`](Reduce.lean), [`Proof.lean`](Proof.lean) | the pieces together, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the facts about the statement and its two other forms (section 4) |

## Is it new?

**Fairly sure.** Nobody was found with this theorem, for sets, for lattices of bounded breadth, or for graphs with no large induced matching. For VC dimension at most 2 the conjecture was known for families of every size, and this theorem does not contain that.

**What was searched**, on 24 December 2026: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjecture and of the objects (union-closed, intersection-closed, VC dimension, shattered sets, breadth, width and order dimension of a lattice, induced matchings);
the titles and abstracts of 132 papers of May to December 2026 on union-closed families or by Frankl; GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches. The nearest pages were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| VC dimension at most 2: one half for families of every size, with all cases of equality. For any d: some element in about 1/d of the members | P. Wu and Q. Peng, ["Half-Frequency at VC Dimension Two and Entropy Barriers for Conditional Union Sampling in Union-Closed Families"](https://github.com/zxcipo753/union-closed-vc-two-and-pair-record-entropy-barriers) | December 2026 |
| Lattices of breadth at most 2, of every size | V. Joshi and B. Waphare, "Frankl's Conjecture for a subclass of semimodular lattices", Categ. Gen. Algebr. Struct. Appl. 11, 197–206 | 2019 |
| The entropy method | J. Gilmer, [arXiv:2211.09055](https://arxiv.org/abs/2211.09055) | 2022 |
| About 40.43% for every family | B. Dumitru, [Hexagon 2612.04815](https://hexagonmath.org/abs/2612.04815); K. Wang, [Zenodo 25507433](https://zenodo.org/records/25507433) | December 2026 |
| One half for families with at least half of all the subsets of the ground set; the opposite end, since a family of VC dimension d on n elements has only about n^d sets | I. Karpas, [arXiv:1708.01434](https://arxiv.org/abs/1708.01434) | 2017 |
| The form of the conjecture for graphs | H. Bruhn, P. Charbit, O. Schaudt and J. A. Telle, [arXiv:1212.4175](https://arxiv.org/abs/1212.4175) | 2012 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here; the full text of the paper of Joshi and Waphare, of which only the abstract was read; the PDF files behind the nearest Zenodo records, of which the record pages were read; and three of the code searches on GitHub, which were cut off by its limits. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/verify.py`](code/verify.py): a test of the steps of the proof on numbers and on small families.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
