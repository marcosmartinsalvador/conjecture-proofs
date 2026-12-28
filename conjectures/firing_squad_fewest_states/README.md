# The firing squad needs at least five states, at any speed

**Theorem.** No cellular automaton with four states, the firing state included, solves the firing squad synchronization problem for all lines of n ≥ 2 cells, however long it takes. Every such rule already fails on a line of at most 29 cells.

**This is proved by a complete computer search, not in Lean.** So the smallest number of states that solves Myhill's problem of 1957 is 5 or 6: six are enough (Mazoyer 1987), and three were known to be too few (Settle 1999). Four states had been excluded only for solutions in the shortest possible time (Balzer 1967, Sanders 1994). Whether five are enough stays open. The search and the proof were made with Claude.

**Read:** [written proof](PROOF.md) (two pages) · [idea of the proof](#idea-of-the-proof) · [the program](code/chk4.c) (43 lines) · [the counts](code/counts.txt)

**How to cite.** Marcos Martín Salvador, "The firing squad needs at least five states, at any speed", conjecture-proofs, 28 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/firing_squad_fewest_states>.

| | |
|---|---|
| Kind | Partial result: four states are excluded at any speed; five stay open |
| Outcome | Four states are never enough |
| Source | [T. Correa, B. Gustavo, L. Lemos and A. Settle, "An Overview of Recent Solutions to and Lower Bounds for the Firing Synchronization Problem", arXiv:1701.01045](https://arxiv.org/abs/1701.01045), Section 4.1 |
| Machine check | **None in Lean.** A complete search with 1.92 million million cases, run twice, and checked on random parts by two other programs. See [how it was checked](#how-it-was-checked) |
| Review | A separate session that did not write the proof or the programs read both line by line, compared the statement with the literature, and repeated parts of the search with its own program (28 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A line of soldiers must fire at the same moment. Each soldier sees only the two next to them, and each can remember only a few things. The soldier at the left end, the general, gives the order. All soldiers follow the same rule, and the same rule has to work for a line of any length. John Myhill asked for such a rule in 1957.

The fewer things a soldier can remember, the harder it gets. The things to remember are called *states*, and firing is one of them. The shortest possible time for n soldiers is 2n − 2 steps, and most work is about rules that reach it. But a rule that may take longer could perhaps do with fewer states, and for such rules four states were open.

This page shows that four states never work, however slow the rule may be. There are 4⁴³ rules with four states, a number of 26 digits. A program goes through all of them, many at a time, and every one fails on a short line.

The best rule comes close: it makes every line of 2 to 14 soldiers fire together, and fails with 15 ([its times](code/best_rule.txt)).

**What is not proved.** Whether five states are enough, at any speed or in the shortest time.

## The statement as printed

The overview of Correa, Gustavo, Lemos and Settle, Section 4.1:

> The most significant open problem in the area is whether there exists a complete 5-state solution to the FSP on a one-dimensional array.

And in the same section, on solutions that are not in the shortest time:

> Evidence suggests that finding a non-minimal-time solution may lead to solutions with fewer states

## What is proved

A rule is a table that gives the next state of a cell from its own state and the states of its left and right neighbours. The line starts with the general at the left end and all other cells quiet. The rule solves the problem if for every n ≥ 2 there is a time at which all n cells are in the firing state, and no cell was in it before.

Choices made in reading the problem:

- The place beyond each end of the line is an extra border symbol that a cell can see. It is not counted as a state, as usual.
- A quiet cell stays quiet if its neighbours are quiet, also at the right end of the line. Nothing else is assumed about the rule. In particular it need not treat left and right alike.
- The general's state is neither the quiet state nor the firing state. Otherwise the problem cannot be solved: a quiet line stays quiet, and a general who starts by firing fires alone.
- Rules with fewer than four states are included, since a state may stay unused.

## Idea of the proof

**No rule can beat 2n − 2 steps.** This is well known. The general cannot know where the line ends before a signal has gone to the end and come back. If a line fired earlier, the general of a much longer line would fire at that moment too, while the far end is still quiet.

**Go through all rules at once.** Start with an empty table and run the line of 2 cells, then 3, then 4, and so on. When a step needs an entry that is not in the table yet, try all four values. Give up a partial table when a line repeats an earlier situation without firing, when only some of its cells fire, or when it fires too early. Each time this rules out all tables that contain the partial one. After the line of 15 cells no table is left.

**Count what survives.** For every length the program counts how many of the 4⁴³ tables are still good. This number does not depend on how the search is organised, so it can be compared between runs and programs.

| Good for the lines of | Number of tables |
|---|---|
| 2 cells | 3,402,101,232,115,281,878,319,104 |
| 2 to 5 cells | 12,144,841,032,952,334 |
| 2 to 8 cells | 1,670,165,423 |
| 2 to 11 cells | 8,348 |
| 2 to 14 cells | 4 |
| 2 to 15 cells | 0 |

The last four are one rule with an entry that is never used. All the counts are in [`PROOF.md`](PROOF.md).

## How it was checked

**There is no machine check in Lean.** The proof is a case distinction with 1,920,923,937,721 cases, far more than Lean can go through. What stands behind it is this:

- **The program is short.** [`code/chk4.c`](code/chk4.c) has 43 lines and uses no trick: no symmetry, no learning, no jumping back.
- **The search was run twice**, each time in 20,000 parts and about 50 hours of one processor core, with the missing entries tried in two different orders. The parts are then different, and all counts came out the same. [`code/parts.csv`](code/parts.csv) lists the number of cases of every part, so that anyone can repeat single parts.
- **A second program** does the same in the plainest way and shares nothing with the first: [`code/plain.cpp`](code/plain.cpp). On 397 parts chosen at random from the two runs it gave exactly the same counts.
- **A third program**, written by a session that knew only the text of the proof, keeps account of all 4⁴³ tables: [`code/part.cpp`](code/part.cpp). It shows that the splitting into parts leaves none out, and it gave the same numbers on 40 random parts.
- **Published numbers agree.** For solutions in the shortest time, that program finds 27 partial tables that are good for the lines of 2 to 8 cells and none for 2 to 9, as in [Giam's paper](https://arxiv.org/abs/2611.11080) (Proposition 6.2).
- **A few lines of Python** ([`code/m3.py`](code/m3.py)) give the same count for the line of 2 cells.

To repeat one part: `gcc -O3 -march=native -o chk4 chk4.c`, then `./chk4 40 PART 20000 14 0` with a part from 0 to 19,999. It takes about ten seconds.

## Is it new?

**Fairly sure.** No proof that four states fail at any speed was found.

**What was searched**, on 24, 25 and 28 December 2026: arXiv, OpenAlex, zbMATH, Zenodo and Hexagon, by the names of the problem and its authors; GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**What was known**

| Result | Who | When |
|---|---|---|
| Six states are enough, in the shortest time | [J. Mazoyer](https://doi.org/10.1016/0304-3975(87)90124-1), checked in Coq by J. Duprat (2002) | 1987 |
| Four states are too few in the shortest time | R. Balzer; [P. Sanders](https://algo2.iti.kit.edu/sanders/papers/parcella94.ps.gz), who corrected Balzer's search | 1967, 1994 |
| Three states are too few at any speed; four are too few at any speed under some extra conditions | A. Settle, thesis | 1999 |
| Four states are enough if only lines of 2, 4, 8, 16, … cells count | J.-B. Yunès | 2008 |
| Another proof for four states in the shortest time, and limits on a five-state rule | [K. K. Giam](https://arxiv.org/abs/2611.11080) | 2026 |

Some papers and surveys say that there is no four-state solution and leave out the words "in the shortest time". Those we could trace go back to Balzer. His search and that of Sanders only looked at rules that fire at time 2n − 2; the overview says so in its Section 2.3.

**Not readable:** MathSciNet, the thesis of A. Settle (1999), the survey of H. Umeo (2012) and the full text of J.-B. Yunès (2008). What is said about them here comes from the overview. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`PROOF.md`](PROOF.md): the proof.
- [`code/chk4.c`](code/chk4.c): the search. [`code/runall.py`](code/runall.py) runs all parts, [`code/sums.py`](code/sums.py) adds them up; the result is [`code/counts.txt`](code/counts.txt).
- [`code/parts.csv`](code/parts.csv): the number of cases of each part, in both runs.
- [`code/plain.cpp`](code/plain.cpp): the second program. [`code/cmp.py`](code/cmp.py) compares the two on random parts.
- [`code/part.cpp`](code/part.cpp): the third program.
- [`code/m3.py`](code/m3.py): the count for the line of 2 cells. [`code/sim.py`](code/sim.py) runs a single rule; its output for the best one is [`code/best_rule.txt`](code/best_rule.txt).
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
