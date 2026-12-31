# Balancing k orders at once needs more than √k + log n

**Theorem.** There is a constant c > 0 such that for all 3 ≤ k ≤ n some k orders of n things have this property: however the things are coloured +1 and −1, in one of the orders some initial piece has a sum of absolute value at least c·√(k(1 + log(n/k))). Hence no constant C makes C(√k + log n) enough for all k ≤ n.

**Checked in Lean, in full** (with c = 1/122). The survey of Bansal and Nikolov (July 2026) says that, as far as was known, the bound of Spencer, Srinivasan and Tetali, √k·log n, could be improved to O(√k + log n). It cannot. This is a partial result on the larger question, the exact order for all k and n, which stays open. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Balancing k orders at once needs more than √k + log n", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/permutation_discrepancy>.

| | |
|---|---|
| Kind | Partial result: √k + log n is not enough; the exact order for all k and n stays open |
| Outcome | Lower bound √(k log(n/k)), up to a constant |
| Source | [N. Bansal and A. Nikolov, "Discrepancy Theory: An Algorithmic and Geometric Perspective", arXiv:2608.00140](https://arxiv.org/abs/2608.00140), section 3.4, after Theorem 3.22 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the survey by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n people and line them up in k different ways: by age, by height, by name, and so on. Now give each person a red or a blue shirt. The wish is that in every line, and wherever you stop counting, red and blue are almost equally many so far. How large must the largest imbalance be, for the worst k lines?

For one line, colour by turns and the imbalance is never more than 1. Two lines can also be done with a constant. For three lines Beck conjectured the same, and Newman and Nikolov showed in 2011 that it fails: three orders can force an imbalance of order log n.

For many lines the best method known (Spencer, Srinivasan and Tetali) keeps the imbalance below a constant times √k·log n. From below only two separate reasons for imbalance were known: log n, already for three lines, and √k, for k ≤ n. So it was possible that the two just add up. This page shows that they do not: for k = (log n)², for example, √k + log n is about 2 log n, while some orders force at least a constant times (log n)^1.5.

**What is not proved.** The exact order: it now lies between √(k log(n/k)) + log n and √k·log n. The new bound helps when k is much larger than log n and much smaller than n; outside that range the older bounds are as good. For a fixed number of orders nothing changes.

## The statement as printed

Bansal and Nikolov, on the bound √k·log(2n):

> It is open, however, whether the bound √k log(2n) is asymptotically tight both in k and n. It is consistent with current knowledge that this bound can be improved to O(√k + log n), for example.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says two things:

1. there is a c > 0 such that for all 3 ≤ k ≤ n there are k permutations of n elements for which every D that some colouring achieves is at least c·√(k(1 + log(n/k)));
2. there is no C such that for all 1 ≤ k ≤ n and all k permutations of n elements some colouring achieves C(√k + log n).

A colouring gives each element +1 or −1. It achieves D if in each of the k orders the sum of the first i colours is between −D and D, for every i.

[`Checks.lean`](Checks.lean) proves two small facts that would fail if the definitions were wrong: one order can always be kept within 1, and nothing can be kept below 1.

## Idea of the proof

**1. The things and the orders.** A thing is a pair (z, w): z is a vector with m digits 0, 1, 2, and w is a string of h digits 0, 1, 2. There is one order for each linear form a on the vectors and each shift i in {0, 1, 2}: sort first by the value of a at z, then by the string w after adding i to each of its digits.
That makes k = 3^(m+1) orders of n = 3^(m+h) things.

**2. One level gives √k.** Fix a piece of the string tree and add up the colours of all things with the same z in it. The result X(z) is a sum of an odd number of odd numbers, so it is never 0. A linear form cuts the vectors into three classes. Averaged over all forms, the square of the sum of X over a class is at least a constant times k,
because a nonzero vector is sent to 0 by exactly one third of the forms.

**3. The levels add up in squares.** Take a class and compare what comes before a string w and what comes after it, summed over the three shifts. Digit by digit, this is a sum of h terms, one for each level of the tree, and each term has mean zero when its own digit varies. So the terms are orthogonal, like the steps of a fair game,
and the mean square of the sum is the sum of the h mean squares.

**4. Together.** If all initial sums are at most D, the mean square in step 3 is at most a constant times D². By step 2 each of the h levels gives at least a constant times k. So D² is at least a constant times k·h, and h is about log(n/k).

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh permutation_discrepancy --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=permutation_discrepancy  result : Claim  (Claim as defined in conjectures/permutation_discrepancy/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 1c79d96a641acbd1   proof sha256: 9f1d04a5b167d71c   files:Statement Kernel Tree Fin Bound Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found with a lower bound for k permutations above the larger of √k and log n in this range.

**What was searched**, on 31 December 2026, before the proof was written in Lean and again before this page: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, under the names of the problem (discrepancy of permutations, Beck's three permutations conjecture, prefix sums); every title of 2025 and 2026 that this returned; general web searches; and the public collections
and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest papers were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Imbalance O(√k·log n) is always possible; for k ≥ n a lower bound √(n log(2k/n)), up to a limit of n | J. Spencer, A. Srinivasan, P. Tetali, "The discrepancy of permutation families" (note) | 2001 |
| Three orders can force order log n, against Beck's conjecture | A. Newman, A. Nikolov (with O. Neiman) | 2011, 2012 |
| A shorter proof, and the remark that it is open whether the upper bound is tight for 3 < k = o(n) | C. Franks, [arXiv:1811.01102](https://arxiv.org/abs/1811.01102) | 2018 |
| The question quoted above | N. Bansal, A. Nikolov, [arXiv:2608.00140](https://arxiv.org/abs/2608.00140) | 2026 |

The strings with a shift in each digit come from the orders for k = 3 in this earlier work.

**Not searched, or not readable:** MathSciNet; three queries that Zenodo refused for their number (DataCite, which covers Zenodo, was asked instead). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean lemmas.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
