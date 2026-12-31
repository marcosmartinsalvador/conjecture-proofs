# Sorting in k rounds takes about n^(1+1/k)·(log n)^(1−1/k) comparisons

**Theorem.** Count comparisons in the worst case and without coins. For every fixed k ≥ 1 there are constants c, C > 0 such that for every n ≥ 2 some method sorts n things in k rounds with at most C·n^(1+1/k)·(log n)^(1−1/k) comparisons, and no method always uses fewer than c·n^(1+1/k)·(log n)^(1−1/k).

**Checked in Lean, in full.** For three or more rounds both halves are better than the bounds known before, from 1986 and 1988, and they meet. For two rounds the lower half was known (Alon, Azar and Vishkin 1986) and the upper half is new. So for every fixed number of rounds the question is settled, up to a constant factor. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Sorting in k rounds takes about n^(1+1/k)·(log n)^(1−1/k) comparisons", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/round_sorting>.

| | |
|---|---|
| Kind | Full resolution for every fixed number of rounds, up to a constant factor |
| Outcome | The order is n^(1+1/k)·(log n)^(1−1/k), between the two old bounds |
| Source | [N. Alon, Y. Azar and U. Vishkin, "Tight complexity bounds for parallel comparison sorting", FOCS 1986](https://doi.org/10.1109/SFCS.1986.57), Theorems 3.3 and 3.4 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n players, and suppose that the better one always wins. You want to know the exact ranking, but there are only k days of matches, and all matches of a day are fixed in the morning. Each morning you know the results of the days before. How many matches do you need?

With one day, every pair has to play, about n²/2 matches. Each further day helps a lot, because many pairs are settled through chains ("A beat B, B beat C, so A is better than C") and need no match of their own.

Häggkvist and Hell asked in 1981 how much sorting costs in a fixed number of rounds. The power of n was known, n^(1+1/k). The power of the logarithm was not:

| | Comparisons for k rounds | For three rounds |
|---|---|---|
| Needed (Alon, Azar, Vishkin 1986; Alon, Azar 1988) | order n^(1+1/k)·(log n)^(1/k) | n^(4/3)·(log n)^(1/3) |
| Enough (Bollobás 1988) | order n^(1+1/k)·(log n)^(2−2/k) / (log log n)^(1−1/k) | n^(4/3)·(log n)^(4/3) / (log log n)^(2/3) |
| **Needed and enough, new** | **order n^(1+1/k)·(log n)^(1−1/k)** | **n^(4/3)·(log n)^(2/3)** |

A survey of 2000 by Gasarch, Golub and Kruskal lists both old bounds and says: "The tables yield many open questions about closing these gaps." Trevisan (version of September 2025) still gives them as the best known.
(The paper of 1986 also calls order n^(1+1/k)·log n "known" for fixed k. The survey says that this "is not known to be true". The new bound is below both.)

**What is not covered.**

- The constants depend on k, and they are huge. The theorem is about growth for a fixed k, not about a practical method, and it says nothing when k grows with n.
- The matches are shown to exist by a random choice; no explicit list is given. The method itself tosses no coins and works for every ranking.
- With coins, and counting the average number of comparisons, the order n^(1+1/k) is enough (also from the paper of 1986). So having no coins costs at least a factor (log n)^(1−1/k).

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). An order of the n things is a permutation σ. A method gives for each round i and each σ a graph Q(i, σ), the pairs asked in round i, such that

1. Q(i, σ) depends only on the answers of the rounds before i;
2. two orders that give the same answers in all k rounds are equal.

It uses at most m comparisons if |Q(1, σ)| + … + |Q(k, σ)| ≤ m for every σ. `Claim` says that for every k ≥ 1 there are c > 0 and C such that for all n ≥ 2 some method uses at most C·n^(1+1/k)·(log n)^(1−1/k), and every m that works for some method is at least c·n^(1+1/k)·(log n)^(1−1/k).

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: two things need exactly one comparison; at least one comparison is needed in any number of rounds; one more round never costs more.

## Idea of the proof

### Enough

**1. One good graph.** Colour the things at random, 24^8 times, with few colours, and ask every two things that share a colour. Add a list T of further pairs. Put the things in their true order. In each colouring a thing can jump to the next one of the same colour, and the answers say that this goes up. Chains of about log n such jumps end in very many different places, so a pair of things that is not settled by chains would leave a large set of pairs that T has to miss. If too many pairs were unsettled, T, chosen well, could not miss all of them.
Earlier proofs followed the jumps for one step only, and lost a factor there.

**2. It works inside every subset.** The same graph leaves few unsettled pairs in every subset of the things, whatever the order is. This says more than a small total: for every short stretch of the ranking, at most a constant times as many things as it has places could still belong there.

**3. Go on inside.** Cut the ranking into short blocks. Sort the candidates of every block in the k − 1 rounds that are left, all blocks at the same time.

### Needed

An adversary answers the questions and keeps many orders possible. After each round it holds many pairs of groups (A, B), with nothing known between A and B, and each group cut into many levels.

**1. Shift.** The next round asks a limited number of pairs. Put the levels of A next to the levels of B with a shift. Each pair of levels is used by one shift only, so some shift meets few of the questions.

**2. Pick.** Inside two levels that stand next to each other, pick smaller groups with no question between them, and cut them into new levels with no question inside a level. The groups shrink by a factor of about (questions per thing) / log n in each round, and no more.

**3. The end.** In the last round every pair between the two groups of a pair has to be asked, since the two things could stand next to each other in the order. Counting these pairs gives the bound.

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh round_sorting --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=round_sorting  result : Claim  (Claim as defined in conjectures/round_sorting/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 2ce13fa5fa8b87cb   proof sha256: d1ec5e7dee4f2b4e   files:Statement Pick Kernel Second Core Next Colour Rand Upper Rank Step Fam Refine Down NumStep NumRound NumUp NumLow Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found who improved either old bound for a fixed number of rounds. For two rounds the lower bound is not new, and for one round nothing is new.

**What was searched**, on 31 December 2026, before the proof was written in Lean and again after it: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, under the names of the problem (sorting in rounds, parallel comparison sorting, Valiant's model, almost sorting in one round); every title since 2024 that this returned; the papers since 2015 that cite the sources below; general web searches; and the public collections
and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest papers were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The question; the power n^(1+1/k) as a lower bound for fixed k | R. Häggkvist, P. Hell, "Parallel sorting with constant time for comparisons" | 1981 |
| Two rounds with order n^(3/2)·log n | B. Bollobás, A. Thomason, "Parallel sorting" | 1983 |
| At least order n^(1+1/k)·(log n)^(1/k); order n^(1+1/k) is enough with coins; the best bounds for two rounds | N. Alon, Y. Azar, U. Vishkin | 1986 |
| The upper bound for every fixed number of rounds | B. Bollobás, "Sorting in rounds"; see also N. Alon, Y. Azar, "Sorting, approximate sorting, and searching in rounds" | 1988 |
| Order m^(1+1/r) in r rounds for a *random* order and with errors allowed: another question | "Adaptive Diacrimetry", [Zenodo 25731490](https://doi.org/10.5281/zenodo.25731490) | 2026 |
| The old bounds as the best known | C. Trevisan, [arXiv:2310.09483](https://arxiv.org/abs/2310.09483) | 2025 |

**Not searched, or not readable:** MathSciNet; the two papers of 1988 (their bounds are quoted from the survey of 2000 and from Trevisan); some queries that Zenodo refused for their number (DataCite, which covers Zenodo, was asked instead). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
