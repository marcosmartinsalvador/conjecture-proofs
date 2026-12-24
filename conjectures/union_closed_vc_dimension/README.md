# Union-closed families of small VC dimension

**Theorem.** Let F be a finite family of N ≥ 2 sets, closed under union, and let d be its VC dimension. Then some element lies in at least (1/2 − 5 (d / ln N)(1 + ln(ln N / d))) · N of the sets. So for each fixed d the share tends to one half as N grows.

**The whole proof is checked in Lean.** This is a partial result on Frankl's union-closed sets conjecture (1979), which asks for one half in every family and stays open. Known before: a share of about 40.43% in every family, and exactly one half when d ≤ 2 (Wu and Peng, December 2026).
The bound speaks about very large families: it beats 40.43% when ln N is above about 360 d. For a fixed d, and for d that grows much more slowly than here, two companion pages now have more than one half for all large enough families ([fixed d](../union_closed_bounded_vc/), [growing d](../union_closed_loglog/)). The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) (two pages) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Union-closed families of small VC dimension", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/union_closed_vc_dimension>.

| | |
|---|---|
| Kind | Partial result: the conjecture up to any ε, for families whose VC dimension is small against ln N |
| Outcome | Proved up to ε for small VC dimension |
| Source | P. Frankl (1979), as stated in [H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture", arXiv:1309.3297](https://arxiv.org/abs/1309.3297) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 1,200 lines of Lean in 8 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the theorem and the source by a separate session that did not write it (24 December 2026) |
| New? | Partly anticipated: the case d ≤ 2 was known, in a sharper form. See [is it new?](#is-it-new) |

## Overview

Take a collection of sets such that the union of any two of them is again in the collection. Is there always an element that lies in at least half of the sets? Frankl asked this in 1979, and it is still open. In 2022 Gilmer proved with a short argument about entropy that some element lies in at least 1% of the sets. Others soon
raised this to 38.2%, and in December 2026 it stands at about 40.43%.

The VC dimension measures how rich a collection is. It is the largest number d such that some d elements appear in the sets of the collection in all 2^d possible combinations. A collection with N sets has d ≤ log₂ N, and d is much smaller when the collection has a simple structure.

This page proves that simple collections nearly satisfy the conjecture. For every ε > 0 there is a constant c > 0 such that, if d ≤ c · ln N, some element lies in at least (1/2 − ε) N of the sets.

**What is not proved.** The conjecture itself. On this page the share stays below one half; the companion pages, written on the same day, prove more than one half for all large enough families, [for each fixed d](../union_closed_bounded_vc/) and [when (d+1) ln(d+2) is at most a small constant times ln ln N](../union_closed_loglog/). What this page adds is an explicit bound, which says something as soon as ln N is above about 49 d. The constants are not small: the bound is above zero only when ln N is above about 49 d, and it is better than the known 40.43% only when ln N is above about 360 d. For smaller families the theorem says nothing new.

## The statement as printed

Bruhn and Schaudt (2013), Section 1:

> **Union-closed sets conjecture.** Any finite union-closed family of sets A ≠ {∅} has an element that is contained in at least half of the member-sets.

The theorem on this page is not asked for in a source; it is a step towards this conjecture.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every type α and every finite family F of finite subsets of α, if A ∪ B is in F for all A and B in F, and F has N ≥ 2 members, then some x in α satisfies

(1/2 − 5 · (d / ln N) · (1 + ln(ln N / d))) · N ≤ number of members of F that contain x,

where d is Mathlib's `Finset.vcDim` of F and ln is the natural logarithm. With N ≥ 2 one has d ≥ 1 and ln N > 0, so nothing is divided by zero.

[`Checks.lean`](Checks.lean) proves two facts about this statement: that `Finset.vcDim` is the VC dimension in the usual sense, and that for each d and each ε > 0 all large enough families of VC dimension at most d have an element in at least (1/2 − ε) N members.

For fixed d this is not true for the cheap reason that some element is in nearly all sets: [`code/verify.py`](code/verify.py) lists families of VC dimension 3, as large as one likes, in which no element is in more than 5/6 of the sets.

## Idea of the proof

**Gilmer's step.** Take two independent random members A and B. Their union is again a member, so it cannot have more entropy than ln N, the entropy of one random member. Reveal the elements one at a time. If every element lay in fewer than (1/2 − ε) N members, the union would seem to have
almost 2(1/2 + ε) = 1 + 2ε times the entropy of one member, which is too much.

**Where this loses.** An exact expansion shows what is lost for each element. The loss is small for an element that is almost decided once the earlier elements are known. It can be large only for the elements that still carry much entropy, and for general families this is where the method stops short of one half.

**The VC dimension.** There are few such elements, because the entropies add up to only ln N. By the lemma of Sauer and Shelah, a family of VC dimension d leaves few different traces on a small set of elements. So the elements with much entropy carry together only about d · ln(ln N / d) of the total ln N. When d is small against ln N,
almost all the entropy sits where nothing is lost.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh union_closed_vc_dimension --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=union_closed_vc_dimension  result : Claim  (Claim as defined in conjectures/union_closed_vc_dimension/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5e8057c5e8c906bd   proof sha256: f9447625d2ba9e0e   files:Statement Process Binary Ineq Traces Family Sum Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by
reading [`Statement.lean`](Statement.lean).

| File | What it proves |
|---|---|
| [`Process.lean`](Process.lean), [`Binary.lean`](Binary.lean) | entropy of a random member revealed one element at a time, by counting |
| [`Ineq.lean`](Ineq.lean) | the exact expansion and the bounds on the loss (steps 2 to 4 of the [written proof](PROOF.md)) |
| [`Traces.lean`](Traces.lean) | few traces on a small set, from Mathlib's lemma of Sauer and Shelah (step 5) |
| [`Family.lean`](Family.lean) | Gilmer's step for a union-closed family (step 1) |
| [`Sum.lean`](Sum.lean) | adding up the losses (step 6) |
| [`Proof.lean`](Proof.lean) | the pieces together, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the two facts about the statement |

## Is it new?

**Partly anticipated.** For VC dimension at most 2 a sharper theorem was known. For dimension 3 or more, nobody else was found with a bound that tends to one half.

**What was searched**, on 24 December 2026, before the proof and after it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjecture and of the objects (union-closed, intersection-closed, VC dimension, shattered sets, breadth of a lattice);
the full text of 35 recent papers on the conjecture, for the words VC, Vapnik, shatter, Sauer and breadth; GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| VC dimension at most 2: exactly one half, with all cases of equality. For any d: some element in about 1/d of the members | P. Wu and Q. Peng, ["Half-Frequency at VC Dimension Two and Entropy Barriers for Conditional Union Sampling in Union-Closed Families"](https://github.com/zxcipo753/union-closed-vc-two-and-pair-record-entropy-barriers) | December 2026 |
| Lattices of breadth at most 2, the same case in the language of lattices | V. Joshi and B. Waphare, "Frankl's Conjecture for a subclass of semimodular lattices", Categ. Gen. Algebr. Struct. Appl. 11, 197–206 | 2019 |
| The entropy method | J. Gilmer, [arXiv:2211.09055](https://arxiv.org/abs/2211.09055) | 2022 |
| About 40.43% for every family | B. Dumitru, [Hexagon 2612.04815](https://hexagonmath.org/abs/2612.04815); K. Wang, [Zenodo 25507433](https://zenodo.org/records/25507433) | December 2026 |
| How much entropy is left once the rare elements are revealed; the nearest in method, without the VC dimension | C. D. Long, [Hexagon 2612.06955](https://hexagonmath.org/abs/2612.06955); D. Ganz, [Hexagon 2612.07043](https://hexagonmath.org/abs/2612.07043) | December 2026 |
| The opposite end: families with few more than 2^d members | A. Ryabinky, [Zenodo 22417186](https://zenodo.org/records/22417186) | September 2026 |

Another conjecture of Frankl, on families of bounded VC dimension in which no set contains another, has also seen new results lately ([arXiv:2611.06860](https://arxiv.org/abs/2611.06860)). It is a different question.

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here; the full text of the paper of Joshi and Waphare, of which only the abstract was read; and about 25 GitHub repositories on the conjecture that were seen by title only. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/verify.py`](code/verify.py): a test of the theorem and of each step on small families.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
