# Hales and Jewett's tic-tac-toe conjecture: twice as many cells as lines is enough for a draw by pairing

**Theorem.** Play tic-tac-toe on the board of side n in d dimensions. Every winning line can be given two cells of its own, with no cell given to two lines, if and only if the board has at least twice as many cells as winning
lines; for n ≥ 2 this means n ≥ 2/(2^(1/d) − 1). On all these boards the second player can draw: when the first player takes one cell of a pair, take the other.

**The whole theorem is checked in Lean.** Hales and Jewett conjectured the draw in 1963; that pairing gives it is the strong form (Golomb and Hales 2002; Beck 2008). Richard Schroeppel had proved the
strong form for n ≥ 3d. Open was the strip from about 2.885d to 3d, which contains infinitely many boards. The proof is one page. It was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Hales and Jewett's tic-tac-toe conjecture: twice as many cells as lines is enough for a draw by pairing", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hales_jewett_pairing>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: there is a draw by pairing exactly when there are at least twice as many cells as winning lines |
| Source | S. W. Golomb and A. W. Hales, ["Hypercube Tic-Tac-Toe"](https://library.slmath.org/books/Book42/files/golomb.pdf), More Games of No Chance, MSRI Publications 42 (2002), page 168; J. Beck, Combinatorial Games: Tic-Tac-Toe Theory, Cambridge University Press, 2008, Open Problem 34.1, page 463. Both go back to A. W. Hales and R. I. Jewett, ["Regularity and positional games"](https://doi.org/10.1090/S0002-9947-1963-0143712-1), Trans. Amer. Math. Soc. 106 (1963), 222–229 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 1,100 lines of Lean in 6 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with both sources by a separate session that did not write it (24 December 2026). It says what they say |
| New? | Partly anticipated: for n ≥ 3d the result is Schroeppel's. For the boards below that, no proof was found anywhere. See [is it new?](#is-it-new) |

## Overview

Ordinary tic-tac-toe is played on a 3 × 3 board. One can also play on a board of side n in d dimensions, which has n^d cells; a winning line is a row of n cells, along an axis or along a diagonal of any kind. There are ((n+2)^d − n^d)/2 of them. The first player to fill a line wins.

The second player can never do better than a draw, if the first player plays well. There is one very simple way to get it. Give every winning line two cells of its own. Whenever the first player takes one cell of such a pair, take the other one. Then the first player never owns both, and
so never fills a line. On the 5 × 5 board it works like this; the two cells with the same letter belong to one line, and one cell is left over:

```
K A A I J
F G H B B        A to E: the five rows, from top to bottom
F C L I C        F to J: the five columns, from left to right
D L . D J        K, L:   the two diagonals
E G H E K
```

This can only work if there are at least twice as many cells as lines. On the 4 × 4 board there are 10 lines and only 16 cells, so there it is impossible. **Is counting the only obstacle?** The conjecture says yes, in every dimension. This page proves it.

In the plane the condition says n ≥ 5, in space n ≥ 8, and in d dimensions about n ≥ 2.885d (the exact constant is 2/ln 2).

## The statement as printed

S. W. Golomb and A. W. Hales, page 168, where the board is n^k:

> The *Hales–Jewett Conjecture* is that for every k, when n ≥ 2/(2^(1/k) − 1), i.e. for all n ≥ ⌈2/(2^(1/k) − 1)⌉, the second player can force a draw. A stronger conjecture would be that for each k, for all n ≥ n_k = ⌈2/(2^(1/k) − 1)⌉, a draw for the second player by "pairing strategy" can be found.

J. Beck, page 463:

> **Open Problem 34.1** ("Hales–Jewett Conjecture") (a) If there are at least twice as many points (i.e. cells) as winning lines, then the n^d Tic-Tac-Toe game is always a draw. (b) What is more, if there are at least twice as many points as winning lines, then the draw is actually a Pairing Strategy Draw.

This is not the Hales–Jewett *theorem*, from the same paper, which says that in high dimensions there is no draw at all.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for all natural numbers n and d, there is a draw by pairing on the board of side n in d dimensions if and only if 2 × (number of winning lines) ≤ n^d.

- A cell is a list of d numbers from 0 to n − 1. A winning line is the set of cells traced by a point of which each coordinate stays constant, runs from 0 up to n − 1, or runs from n − 1 down to 0, and at least one coordinate runs. A line and its reverse are the same set and count once.
- A draw by pairing gives each winning line a set of two of its own cells, and the sets of different lines have no cell in common.
- This is part (b) of Beck's problem, with the converse, which is only counting.

[`Checks.lean`](Checks.lean) goes with it. It proves, also in Lean:

- **the game itself** (`second_player_holds`), which is part (a): if there are at least twice as many cells as lines, the second player has a strategy that looks only at the moves made so far, takes a free cell whenever there is one, and against which the first player never fills a winning line;
- the number of lines, ((n+2)^d − n^d)/2 for n ≥ 2, so 8 lines on the 3 × 3 board and 76 in the 4 × 4 × 4 cube;
- the condition in the form 2n^d ≥ (n+2)^d, and that 5² and 8³ have a draw by pairing while 4² and 7³ do not.

## Idea of the proof

**Weights instead of pairs.** By Hall's marriage theorem it is enough to do the pairing with fractions: every line hands out a total weight of 2 to its own cells, no weight is negative, and no cell receives more than 1 in all. There are at least twice as many cells as lines, so this
works if **every cell receives the same amount**. The naive way, 2/n to each cell of each line, does not do that: a cell such as (1, 1, …, 1) lies on many more lines than most.

**Lines with two or more running coordinates.** Put the values v and n+1−v into one class. Such a line gives equal weights to its cells, but only at the moments v whose class does not occur among the fixed coordinates of the line. Seen from a cell p, this is easy to add up: p receives weight from exactly
one line for each class that occurs at least twice in p, namely the line in which all the coordinates of p in that class run. So p receives

    G(p) = (number of classes that occur at least twice in p) / (1 + number of classes that do not occur in p).

**Lines with one running coordinate.** These d lines through p have to make up for the difference. Let g_i(p) be the average of G over all cells that agree with p in the first i coordinates. The line along coordinate i gives p the weight 2/n − g_i(p) + g_(i−1)(p). Along the line the
corrections cancel, because g_(i−1) is the average of g_i. At the cell p they add up, one after another, to g_0 − G(p). So in all p receives 2d/n + g_0, which does not depend on p.

**No weight is negative.** This comes down to one inequality: when one coordinate of a cell changes, G exceeds its average by at most 2/n. It follows by counting classes, and it holds as soon as half of n, rounded down, is at least d − 1. The condition of the conjecture gives n ≥ 2d, which is more than enough.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh hales_jewett_pairing --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=hales_jewett_pairing  result : Claim  (Claim as defined in conjectures/hales_jewett_pairing/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 944c086600c41e1a   proof sha256: 0a23b7e13e38c675   files:Statement Words Local Straight Diagonal Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the sources say is a judgement made by reading [`Statement.lean`](Statement.lean) next to them.

The game itself, `second_player_holds`, is in [`Checks.lean`](Checks.lean), outside `Claim`. Lean accepts it with the same three axioms, but the output above does not cover that file.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Words.lean`](Words.lean) | lines as words, and how many there are | notation |
| [`Local.lean`](Local.lean) | the inequality for G | last section |
| [`Straight.lean`](Straight.lean) | the weights of lines with one running coordinate | weights, 2 |
| [`Diagonal.lean`](Diagonal.lean) | the weights of the other lines | weights, 1 |
| [`Proof.lean`](Proof.lean) | Hall's theorem, the total, and `theorem result : Claim` | |
| [`Checks.lean`](Checks.lean) | the game, the number of lines, small boards; not used in the proof | |

Before the Lean version, two programs tested the statement and the proof. [`code/flow.py`](code/flow.py) decides by exact maximum flow whether a pairing exists; it does at the two smallest allowed sides for every d up to 22.
[`code/proofcheck.py`](code/proofcheck.py) computes the weights of the proof with exact fractions on 36 boards with d ≤ 5: all loads are equal and no weight is negative.

## Is it new?

**Partly anticipated.** For n ≥ 3d the result is Schroeppel's. For the boards from 2/(2^(1/d) − 1) up to there, no proof, no counterexample and no claim of either was found anywhere. The first boards that are new here are 17⁶, 23⁸, 25⁹, 28¹⁰ and 29¹⁰.
Beck (page 464) says of this range, about 2.885 < n/d < 3, that it "represents infinitely many unsolved cases".

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The conjecture, and a draw by pairing for n ≥ 3^d − 1 (n odd) and n ≥ 2^(d+1) − 2 (n even) | A. W. Hales and R. I. Jewett | 1963 |
| A draw by pairing for n ≥ 4d | J. Beck | 2008 |
| **A draw by pairing for n ≥ 3d (d even) and n ≥ 3d − 1 (d odd)**, by fractional weights | **R. Schroeppel**, in Beck's book, pages 464 and 634–638 | 2008 or before |
| A draw by pairing at the smallest allowed side for d ≤ 5: sides 2, 5, 8, 11 and 14 | S. W. Golomb and A. W. Hales; for d = 4 and 5 they say "reported" | 2002 |
| **Part (a), some draw for the second player, for all but finitely many boards** | **J. Beck** | 2008 or before |

The use of fractional weights is Schroeppel's idea too; the weights here are different ones. O. Patashnik had conjectured more (1980): that on every board, no family of lines has fewer cells per line than the family of all lines. D. Christofides found counterexamples for every n ≥ 3 (J. Combin. Theory Ser. A 114 (2007), 906–918).
There the dimension is large compared with n, so they do not touch the boards of this page.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 1963, 1980 and 2002 and Beck's book (OpenAlex); arXiv, zbMATH Open and Zenodo, by topic;
- GitHub (commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- MathOverflow, Mathematics Stack Exchange and general web searches.

I. Leader's Cambridge lecture notes on hypergraph games (2008) also state the conjecture and call it "Unknown". Two Lean projects of December 2026 treat tic-tac-toe on squares and cubes only ([lean4-tic-tac-toe](https://github.com/vltanh/lean4-tic-tac-toe), [cube5-lean](https://github.com/Lundle22/cube5-lean)).

**Not searched, or not readable:** the paper of 1963 itself, which is known here only through the two later sources; Schroeppel's manuscript, which was never published; the full text of the papers of Patashnik (1980) and Christofides; J. L. Paul, "Tic-Tac-Toe in n-Dimensions" (1978); GitHub code search, which refused; MathSciNet.
If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader, one page.
- [`code/flow.py`](code/flow.py), [`code/proofcheck.py`](code/proofcheck.py): the two test programs.
- [`result.json`](result.json): the data for the front page.
