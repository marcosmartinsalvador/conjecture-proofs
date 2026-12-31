# Sorting in two rounds takes about n^(3/2)·√(log n) comparisons

**Theorem.** There are constants c, C > 0 such that for every n ≥ 2 some method sorts n things in two rounds with at most C·n^(3/2)·√(log n) comparisons, and no method always uses fewer than c·n^(3/2)·√(log n).

**Checked in Lean, in full.** The lower bound was proved by Alon, Azar and Vishkin in 1986. The upper bound is new: the best one before was larger by a factor of about √(log n / log log n). So for two rounds the question is settled, up to a constant factor. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [the argument in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Sorting in two rounds takes about n^(3/2)·√(log n) comparisons", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/two_round_sorting>.

| | |
|---|---|
| Kind | Full resolution for two rounds, up to a constant factor |
| Outcome | The order is n^(3/2)·√(log n): the lower bound of 1986 is the truth |
| Source | [N. Alon, Y. Azar and U. Vishkin, "Tight complexity bounds for parallel comparison sorting", FOCS 1986](https://doi.org/10.1109/SFCS.1986.57), Theorem 3.3 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take n players, and suppose that the better one always wins. You want to know the exact ranking, but there are only two days of matches, and all matches of a day are fixed in the morning. On the second morning you know the results of the first day. How many matches do you need?

With one day, every pair has to play, about n²/2 matches. With two days far fewer are enough: if the first day settles most pairs through chains ("A beat B, B beat C, so A is better than C"), the second day only has to settle the rest.

Häggkvist and Hell asked in 1981 how much sorting costs in a fixed number of rounds. For two rounds the number was known to lie between two bounds:

| | Comparisons for two rounds |
|---|---|
| Needed (Alon, Azar, Vishkin 1986) | order n^(3/2)·√(log n) |
| Enough (Bollobás 1988; Alon, Azar, Vishkin 1986) | order n^(3/2)·log n / √(log log n) |
| **Enough, new** | **order n^(3/2)·√(log n)** |

A survey of 2000 by Gasarch, Golub and Kruskal lists both old bounds and says: "The tables yield many open questions about closing these gaps." Trevisan (version of September 2025) still gives them as the best known.

**What is not covered.**

- Three or more rounds: the exact order stays open there.
- The matches of the first day are shown to exist by a random choice; no explicit list is given. The method itself tosses no coins and works for every ranking.
- With coins, and counting the average number of comparisons, the order n^(3/2) is enough (also from the paper of 1986). So the price of having no coins is now known: a factor √(log n).
- The constant C is huge. The theorem is about growth, not about a practical method.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). An order of the n things is a permutation σ. A method is a graph G, the pairs asked in round one, and for each σ a graph H(σ), the pairs asked in round two, such that

1. H(σ) depends only on the answers of round one;
2. two orders that give the same answers in both rounds are equal.

It uses at most m comparisons if |G| + |H(σ)| ≤ m for every σ. `Claim` says that there are c > 0 and C such that for all n ≥ 2 some method uses at most C·n^(3/2)·√(log n), and every m that works for some method is at least c·n^(3/2)·√(log n).

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: two things need exactly one comparison, and a method that asks nothing in round two has to ask every pair in round one.

## Idea of the proof

Round two asks every pair that round one left undecided. So the upper bound needs one graph with few edges that leaves few pairs undecided in *every* order.

**1. The graph.** Colour the things at random, 24^8 times, with about √(n/log n) colours, and ask every two things that share a colour. Add a list T of about n^(3/2)·√(log n) further pairs.

**2. Jumps.** Put the things in their true order. In each colouring, a thing can jump to the next one of the same colour, and the answer of round one says that this goes up. Different things land in different places. So a chain of about log n jumps is short on average, and it is known to go up from start to end.

**3. Spread.** In a small set of things, colours are almost never repeated. So the chains that start at one thing end in many different places, almost as many as there are chains. Earlier proofs followed the jumps for one step only, and lost a factor there.

**4. The list.** Take an undecided pair u < v that is not too close. Chains going up from u and chains going down from v reach a large set of pairs (x, y) with u ≤ x < y ≤ v. None of these is in T, since otherwise u < v would be known.
If too many pairs were undecided, their sets together would be so large that T, chosen well, had to meet them.

**The lower bound** follows the paper of 1986: with fewer pairs in round one, half of the things can be cut into pairs of blocks with nothing asked between the two blocks of a pair. If the two blocks stand next to each other in the order, round two has to ask every pair between them.

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh two_round_sorting --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=two_round_sorting  result : Claim  (Claim as defined in conjectures/two_round_sorting/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 46d37e1af4fec11f   proof sha256: 463eef0b5d541774   files:Statement Kernel Second Core Next Colour Rand Upper Lower Cut NumLow NumUp Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure**, for the upper bound. Nobody was found who closed the gap for two rounds. The lower bound is not new.

**What was searched**, on 31 December 2026, before the proof was written in Lean and again after it: arXiv, zbMATH Open, OpenAlex, DataCite, Hexagon and GitHub, under the names of the problem (sorting in rounds, parallel comparison sorting, Valiant's model, almost sorting in one round); every title since 2024 that this returned; general web searches; and the public collections
and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest papers were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The question; two rounds with order n^(5/3)·log n | R. Häggkvist, P. Hell, "Parallel sorting with constant time for comparisons" | 1981 |
| Two rounds with order n^(3/2)·log n | B. Bollobás, A. Thomason, "Parallel sorting" | 1983 |
| At least order n^(3/2)·√(log n), at most order n^(3/2)·log n / √(log log n); order n^(3/2) with coins | N. Alon, Y. Azar, U. Vishkin | 1986 |
| The upper bound for every fixed number of rounds | B. Bollobás, "Sorting in rounds"; see also N. Alon, Y. Azar, "Sorting, approximate sorting, and searching in rounds" | 1988 |
| The old bounds as the best known | C. Trevisan, [arXiv:2310.09483](https://arxiv.org/abs/2310.09483) | 2025 |

**Not searched, or not readable:** MathSciNet; the two papers of 1988 (their bounds are quoted from the survey of 2000 and from Trevisan); some queries that Zenodo refused for their number (DataCite, which covers Zenodo, was asked instead). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): the argument in words, with the names of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
