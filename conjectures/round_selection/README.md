# Finding the median in k rounds takes about n^(1+1/M)·(log n)^(1−1/M) comparisons, M = 2^k − 1

**Theorem.** Count comparisons in the worst case and without coins, and write M = 2^k − 1. For every fixed k ≥ 1 there are constants c, C > 0 such that for every n ≥ 2 some method finds the middle one of n things in k rounds with at most C·n^(1+1/M)·(log n)^(1−1/M) comparisons, and no method always uses fewer than c·n^(1+1/M)·(log n)^(1−1/M). The same number is enough for every other place in the ranking.

**Checked in Lean, in full.** For three or more rounds both halves are better than the bounds of 1987 and 1988, and they meet. For two rounds the lower half was known (Alon and Azar 1988) and the upper half is new. So for every fixed number of rounds the question is settled, up to a constant factor. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Finding the median in k rounds takes about n^(1+1/M)·(log n)^(1−1/M) comparisons, M = 2^k − 1", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/round_selection>.

| | |
|---|---|
| Kind | Full resolution for every fixed number of rounds, up to a constant factor |
| Outcome | The order is n^(1+1/M)·(log n)^(1−1/M) with M = 2^k − 1, between the two old bounds |
| Source | [N. Alon and Y. Azar, "Sorting, approximate sorting, and searching in rounds", SIAM J. Discrete Math. 1 (1988) 269–280](https://doi.org/10.1137/0401028), Theorem 1.4 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | A separate session, which did not write the proof or the Lean statement, compared the Lean statement with Theorem 1.4 of the paper on 31 December 2026: they agree |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n players, and suppose that the better one always wins. You do not want the whole ranking, only the player exactly in the middle. There are k days of matches, and all matches of a day are fixed in the morning, when the results of the days before are known. How many matches do you need?

With one day nearly every pair has to play. With two days the number falls to about n^(4/3), with three days to about n^(8/7), and so on: each further day roughly halves the extra power. Häggkvist and Hell found these powers in 1980 for the lower bound, and Pippenger found a method with the same powers in 1987. The power of the logarithm stayed open:

| | Comparisons for k rounds, M = 2^k − 1 | For three rounds |
|---|---|---|
| Needed (Alon, Azar 1988) | order n^(1+1/M)·(log n)^(2/M) | n^(8/7)·(log n)^(2/7) |
| Enough (Pippenger 1987; Alon, Azar 1988) | order n^(1+1/M)·(log n)^(2−2/M) / (log log n)^(1−1/M) | n^(8/7)·(log n)^(12/7) / (log log n)^(6/7) |
| **Needed and enough, new** | **order n^(1+1/M)·(log n)^(1−1/M)** | **n^(8/7)·(log n)^(6/7)** |

Trevisan (version of September 2025) still gives the lower bound above and Pippenger's method as the best known.

**What is not covered.**

- The constants depend on k, and they are huge. The theorem is about growth for a fixed k, not about a practical method, and it says nothing when k grows with n.
- The matches are shown to exist by a random choice; no explicit list is given. The method itself tosses no coins and works for every ranking.
- The lower bound is for the middle place. The best player, or the player at any fixed place, can be found with order n^(1+1/M) (Häggkvist and Hell 1980). What happens for the places between is not settled here.
- With coins far fewer comparisons are enough.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). An order of the n things is a permutation σ. A method for the place t gives for each round i and each σ a graph Q(i, σ), the pairs asked in round i, such that

1. Q(i, σ) depends only on the answers of the rounds before i;
2. two orders that give the same answers in all k rounds have the same thing at place t.

It uses at most m comparisons if |Q(1, σ)| + … + |Q(k, σ)| ≤ m for every σ. `Claim` says that for every k ≥ 1 there are c > 0 and C such that for all n ≥ 2: for every place t some method uses at most C·n^(1+1/M)·(log n)^(1−1/M); and for the place ⌊n/2⌋, counted from 0, every m that works for some method is at least c·n^(1+1/M)·(log n)^(1−1/M).

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: for two things exactly one comparison is needed; at least one comparison is needed in any number of rounds when there are two things or more; one more round never costs more.

## Idea of the proof

### Enough

**1. One good graph.** The first round asks the pairs of the graph that also gives the best way of [sorting in k rounds](https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/round_sorting): colour the things at random many times, ask every two things that share a colour, and add a list of further pairs. Whatever the order is, few pairs stay unsettled inside every subset of the things.

**2. Few candidates.** So only few things can still stand at the wanted place. Every other thing is known to be on one side of it. Hence it is known which place to look for among the candidates.

**3. Go on inside.** Look for that place among the candidates in the k − 1 rounds that are left.

### Needed

An adversary answers the questions and keeps many orders possible. After each round it holds two groups, A and B, next to each other in the ranking and with nothing known between them. B is cut into many levels. In A a little is known, but most things of A have been compared, directly or through chains, with few others. The wanted place falls inside A.

**1. Pick from A.** In the next round choose things of A one by one, and put each new one above the earlier ones. An average argument finds each time a thing that meets few of the things left in one level of B, and that has few chains down to the earlier ones.

**2. Pick from B.** Inside that level choose new levels with no question inside a level.

**3. Move the target.** The things that were not chosen go before or after the new groups. Most things of A may go to either side, and this freedom puts the wanted place back inside the new A. The groups shrink by a factor of about (questions per thing) / log n, and no more.

**4. The end.** In the last round every pair of a thing of A about which little is known and a thing of B has to be asked, since these two could stand at the wanted place and just after it. Counting these pairs gives the bound.

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh round_selection --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=round_selection  result : Claim  (Claim as defined in conjectures/round_selection/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: b61c36c939f5b6fa   proof sha256: 2dad58445b6acb4d   files:Statement Kernel Second Core Next Colour Rand Upper Rank Step Arr PickX Pick Adv AdvStep AdvAll NumStep NumRound NumUp NumLow NumFin Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure.** Nobody was found who improved either old bound for a fixed number of rounds. For two rounds the lower bound is not new, and for one round nothing is new.

**What was searched**, on 31 December 2026: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, under the names of the problem (selection in rounds, median in rounds, parallel selection, Valiant's model); every title since 2024 that this returned; the papers since 2010 that cite the three sources of 1987, 1988 and 1990 below; general web searches; and the public collections
and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest papers were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The power n^(1+1/M) as a lower bound; it is enough for the smallest and for every fixed place | R. Häggkvist, P. Hell, "Graphs and parallel comparison algorithms" | 1980 |
| A method for every place with order n^(1+1/M)·(log n)^(2−2/M) | N. Pippenger, "Sorting and selecting in rounds" | 1987 |
| At least order n^(1+1/M)·(log n)^(2/M) for the middle; a slightly better method | N. Alon, Y. Azar, "Sorting, approximate sorting, and searching in rounds" | 1988 |
| The number of rounds for a given number of comparisons a round, up to a constant factor: another question | Y. Azar, N. Pippenger, "Parallel selection" | 1990 |
| The old bounds as the best known | C. Trevisan, [arXiv:2310.09483](https://arxiv.org/abs/2310.09483) | 2025 |

**Not searched, or not readable:** MathSciNet; the papers of 1980 and 1987 (quoted from the one of 1988, which was read in a scan). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
