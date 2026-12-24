# Monotone graph properties need (3/8 − o(1)) n² questions

**Theorem.** Every nontrivial monotone property of graphs on n vertices has decision-tree complexity at least (3/8 − o(1)) n²: an algorithm that learns the graph only by asking "is this pair an edge?" must, in the worst case, ask that many questions before it knows whether the property holds.

**Checked in Lean, in full.** Oliver's fixed point theorem (1975), in the form of Kahn, Saks and Sturtevant (1984), is proved in Lean for the groups used here, with the open Lean code of Left to Solve (GitHub users IvanWest33 and Semyazi). This is a partial result on the Aanderaa–Karp–Rosenberg conjecture (early 1970s), which asks for all n(n−1)/2 questions and stays open. The best general bound before was n²/3 − o(n²) (Scheidweiler and Triesch, 2013). The proof and the Lean version were made with Claude, except the Lean proof of Oliver's equation, which is Left to Solve's.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Monotone graph properties need (3/8 − o(1)) n² questions", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/evasiveness_general_bound>.

| | |
|---|---|
| Kind | Partial result: a lower bound of (3/8 − o(1)) n² for every n, where the conjecture asks for n(n−1)/2 |
| Outcome | Lower bound (3/8 − o(1)) n², up from n²/3 |
| Source | The Karp conjecture, as stated in [C. A. Miller, "Evasiveness of graph properties and topological fixed-point theorems", arXiv:1306.0110](https://arxiv.org/abs/1306.0110) |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption; about 8,200 lines of Lean in 34 files, 886 of these lines data and about 3,350 copied from Left to Solve's open code. See [how it was checked](#how-it-was-checked) |
| Review | The Lean statement was compared with the sources by a separate session that did not write it (24 December 2026), and checked again by the same session when the assumption was removed |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Suppose you want to know whether an unknown graph on n vertices has some property, say whether it is connected, and the only thing you may do is ask, for one pair of vertices at a time, whether that pair is an edge. A property is *monotone* if adding edges never destroys it, and *nontrivial* if some graphs have it and some do not. The Aanderaa–Karp–Rosenberg conjecture says that every nontrivial monotone property is *evasive*: in the worst case you must ask about all n(n−1)/2 pairs.

The conjecture is known when n is a prime power (Kahn, Saks and Sturtevant, 1984), and for some other small n. For general n, the number of questions needed was known to be at least n²/16 (Rivest and Vuillemin, 1976), then n²/9, n²/4 − o(n²) (Kahn, Saks and Sturtevant), 8n²/25 − o(n²) (Korneffel and Triesch, 2010) and n²/3 − o(n²) (Scheidweiler and Triesch, 2013). This page raises the constant from 1/3 to 3/8, for every n.

**What is not proved.** The conjecture itself, which asks for all n(n−1)/2 questions; even (1/2 − o(1)) n² stays open for general n. The computer step on this page cannot go further with the same four relabellings: with them the finite system has a solution once the threshold is raised from 6 to 6.5.

## The statement as printed

Miller (2013), Chapter 0, the Karp conjecture:

> All nontrivial monotone graph properties are evasive.

The theorem on this page is a lower bound towards this conjecture, not the conjecture itself.

## What is proved

For a property h of graphs on n vertices (a function of the graph with values 0 and 1 that does not change when the vertices are renamed), D(h) is the least depth of a decision tree that computes h with questions "is {x, y} an edge?". Let C_n be the least D(h) over all monotone h that are not constant. The theorem says: for every ε > 0, C_n ≥ (3/8 − ε) n² for all large n. A property that adding edges can only destroy is covered too, by passing to complements.

`Claim` ([`Statement.lean`](Statement.lean)) says this in Lean: for every real ε > 0 there is an N such that for all n ≥ N and every property P of graphs on n vertices that is monotone (in either direction), does not change when the vertices are renamed, and holds for some graph and fails for some graph, if a decision tree of depth at most d computes P, then d ≥ (3/8 − ε) n².

"A decision tree of depth at most d computes f" is written out in the same file as `DecidedIn f d`: either f is constant, or some question is asked first and a tree of smaller depth follows each answer. [`Tree.lean`](Tree.lean) proves that this is the same as a tree, as an object with a depth, that computes f. [`Checks.lean`](Checks.lean) proves small facts about the definitions: every graph occurs, and every property has a decision tree with n(n−1)/2 questions.

## Idea of the proof

**The reduction.** Kahn, Saks and Sturtevant showed that a property on k vertices that is not evasive restricts to a property on k − 1 vertices, unless the star K_{1,k−1} has it and the graph K_{k−1} plus an isolated vertex does not. Going down from n to the largest prime power below n, where every property is evasive, it is enough to bound the properties of this third kind.

**Fixed points.** For such a property, fix some pairs to be edges, some to be non-edges, and leave the rest free. If the property is not evasive on the free pairs, the set of free edge sets on which it fails is a collapsible complex. Oliver's theorem then says: for a group acting on the vertices that has a normal p-subgroup with a cyclic quotient, the complex formed by the orbits has Euler characteristic 1. This is a linear identity among values of the property.

**The world.** Split k vertices into one vertex v, four groups of p vertices each, where p is a prime with p ≡ 11 (mod 12), and a small rest R. The pairs fall into 20 classes (inside a group, between two groups, between v and a group, and so on), and a graph made of whole classes is described by 20 bits. Translations of each group, multiplication by a generator modulo p and permutations of the groups make a group of the right kind, and its orbits on the free pairs are whole classes; the condition p ≡ 11 (mod 12) is what makes the pairs inside a group one orbit. So every choice of fixed and free classes gives an identity among the values of the property on the 2^20 such graphs.

**The finite step.** Together with simple facts (a graph with a vertex joined to all others has the property, a graph with an isolated vertex does not, the property is monotone and symmetric in the four groups) and four explicit relabellings of the vertices, which hold for every p and every size of R, the identities with at least 6p² free pairs have no common solution. This is checked by computer, inside Lean. So for some choice of fixed and free classes the property is evasive on at least 6p² − 2p free pairs. Choosing p close to k/4 gives 6(k/4)² = (3/8) k².

## How it was checked

**The whole proof is checked in Lean**, including the reduction of Kahn, Saks and Sturtevant to smaller graphs and the finite step. Oliver's fixed point theorem (1975), a theorem of algebraic topology that is not in Lean's library Mathlib, enters through one identity about sums, proved in [`OliverAb.lean`](OliverAb.lean): let g be a monotone property of the subsets of a finite set D, false for ∅ and true for D, and let a group of permutations of D preserve g and have a commutative normal subgroup of exponent p, a prime, with a cyclic quotient. If a decision tree computes g with fewer than |D| questions, then the sum of (−1)^{|W|}, over all sets W of orbits whose union does not have g, is 0. This is all the proof needs: its groups are translations of (ℤ/p)⁴ and of ℤ/q. The identity comes from the lemma `oliver_eq` of Left to Solve, which proves in Lean that such a complex is acyclic, applies Smith theory and the Hopf trace formula; their files are copied here as `Oma*.lean`, under the Apache License 2.0, with the changes listed in [`OLIVER_NOTICE.md`](OLIVER_NOTICE.md).

Until 24 December 2026 this identity was an assumption stated inside the claim, and this page said so.

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh evasiveness_general_bound --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=evasiveness_general_bound  result : Claim  (Claim as defined in conjectures/evasiveness_general_bound/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 42c65af9dca62835   proof sha256: 0757a97b44d27074   files:Statement Tree Restrict OmaChain OmaTree OmaSmith OmaRank OmaCount OmaOliver OliverAb Case3Def Graphs Chain PrimeBase PrimeChoice Main Finite Bits World Gamma TestSum FreeOrb FreeCard Fix TestSem TestThm Relab Checker Prep CertData CertCheck Case3 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

**The finite step.** A solver first found that the identities have no common solution. Its answer was turned into a certificate: 6,365 small deductions from 149 of the identities ([`CertData.lean`](CertData.lean)). [`Checker.lean`](Checker.lean) defines a program that checks such a certificate and proves that the program is right, and Lean's kernel runs it in about 80 seconds.

The solver's run can be repeated on its own: [`code/verify_bound.py`](code/verify_bound.py), about 150 lines with CP-SAT of OR-Tools, answers "infeasible" for all the identities ([`code/run_6.log`](code/run_6.log)). Without the four relabellings the system has a solution, even with all identities of weight 5.5 or more ([`code/run_5.5_control_no_tables.log`](code/run_5.5_control_no_tables.log)); with them and only identities of weight 6.5 or more, it has one too ([`code/run_6.5.log`](code/run_6.5.log)).

The files are listed, step by step, at the end of the [written proof](PROOF.md#5-where-it-is-in-lean).

## Is it new?

**Fairly sure.** Nobody was found with a general bound above n²/3 − o(n²) for nontrivial monotone graph properties.

**What was searched**, on 24 December 2026: arXiv, zbMATH Open, OpenAlex, Zenodo, Hexagon and GitHub, under the names of the conjecture (evasiveness, elusiveness, Aanderaa–Karp–Rosenberg, the Karp conjecture) and of the quantity (decision-tree, argument, recognition or query complexity of monotone graph properties); the titles and abstracts of papers of May to December 2026 in combinatorics; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md). The nearest pages were opened. V. Naik's notes and the Lean files of Left to Solve named below were found on the last of these searches. Nothing from Naik's notes is used here; Left to Solve's Lean proof of Oliver's equation is used, with credit.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The topological method, the reduction used here, and the conjecture for prime powers | J. Kahn, M. Saks, D. Sturtevant, Combinatorica 4, 297–306 | 1984 |
| The fixed point theorem | R. Oliver, Comment. Math. Helv. 50, 155–177, used here as stated in Miller's survey (Theorem 4.6) and in L. Lovász and N. Young, [arXiv:cs/0205031](https://arxiv.org/abs/cs/0205031) (Theorem 4.7) | 1975 |
| 8n²/25 − o(n²) | R. Korneffel, E. Triesch, Combinatorica 30 | 2010 |
| n²/3 − o(n²) | T. Scheidweiler, E. Triesch, SIAM J. Discrete Math. 27, 257–265 | 2013 |
| All n(n−1)/2 questions for special properties: containing a fixed graph, for large n; properties preserved by homomorphisms, for every n; containing a cycle of a given length, for every n | R. Shi, [Hexagon 2612.02780](https://hexagonmath.org/abs/2612.02780); D. Ganz, [Hexagon 2612.05897](https://hexagonmath.org/abs/2612.05897) and [2612.05903](https://hexagonmath.org/abs/2612.05903) | December 2026 |
| The known general bounds described as one game of restrictions; restricting to four equal complete parts is worth 3n²/8, in the cases that this restriction covers; a bound above n²/3 for all properties is named there as the open problem | V. Naik, public notes, [`restriction-game.md`](https://github.com/vipulnaik/ark-conjecture/blob/master/notes/restriction-game.md) | September 2026 |
| Work on single sizes such as n = 10, on properties that treat all regular graphs of a degree alike, and on randomized algorithms; none on the general deterministic bound | several groups, among them P. Wu and Q. Peng (Zenodo), V. Naik (the same notes) and the GitHub repository Dugongue/MathProofs | 2026 |
| In Lean: the conjecture for prime powers and for n = 6, with the equation of Oliver's theorem for the groups needed there. **Their proof of that equation is used here** (files `Oma*.lean`) | GitHub users IvanWest33 and Semyazi, in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) | 2026 |

**Not searched, or not readable:** MathSciNet; Oliver's own paper of 1975, whose theorem is taken from the two texts named in the table (and is now proved in Lean for the groups used here); the full text of the paper of Scheidweiler and Triesch, whose bound is taken from its abstract and from later papers; and most of the code that a search on GitHub finds, of which only the pages closest to a general bound were opened. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- `Oma*.lean`: Left to Solve's Lean code (IvanWest33, Semyazi), copied under the Apache License 2.0 ([`OLIVER_LICENSE.txt`](OLIVER_LICENSE.txt), [`OLIVER_NOTICE.md`](OLIVER_NOTICE.md)); [`OliverAb.lean`](OliverAb.lean) turns it into the form used here.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/verify_bound.py`](code/verify_bound.py): the solver's version of the finite step; [`code/run_6.log`](code/run_6.log) is its output for the theorem, and the other logs in [`code/`](code/) are the controls.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
