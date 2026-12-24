# Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area (question of Meir and Moser, 1968)

**Theorem.** There is a rectangle of area π²/6 − 1 = 1/4 + 1/9 + 1/16 + ... that contains one square of side 1/n for every n ≥ 2, with
no two of the squares overlapping. So the squares cover the rectangle except for a set of area zero. One side of the rectangle is 1.00858.

Meir and Moser asked this in 1968. **Letian Cheng was the first to post an answer**, for two other rectangles, on [24 December 2026](https://github.com/LetianCheng-Math/harmonic-squares). The proof here was found
independently, by Claude, on the same day. **It is a proof on paper with a computed start; it is not checked in Lean yet**, and that work is going on. A program with whole numbers places the squares up to number
2³³ − 1, and a written argument places all the others. Both follow, step by step, the paper that settled the twin question, for rectangles 1/n × 1/(n+1), on
[12 December 2026](https://github.com/math-project-lean/harmonic-rectangle-packing). Which shapes of rectangle are possible stays open.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [the programs](code/README.md) · [who had it first](#who-had-it-first)

**How to cite.** Marcos Martín Salvador, "Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/meir_moser_squares>. Letian Cheng had this result first, so please cite [that work](https://github.com/LetianCheng-Math/harmonic-squares) before this page.

| | |
|---|---|
| Kind | Known result: Letian Cheng posted an answer first, on 24 December 2026. Here is an independent proof on paper, with a computed start |
| Outcome | Answered: yes |
| Source | A. Meir and L. Moser, "On packing of squares and cubes", J. Combin. Theory 5 (1968), 126–134, as quoted by [A. Joós, "Perfect packing of squares", arXiv:2212.04121](https://arxiv.org/abs/2212.04121), page 1 |
| Machine check | None for the proof as a whole. The start is a computation with whole numbers that anybody can run again in about eight minutes. See [how it was checked](#how-it-was-checked) |
| Review | A separate session that did not write the proof read it line by line, trying to break it, and ran the first version of the start again (24 December 2026). The start was then programmed afresh by another session, and run again in full |
| New? | No. See [who had it first](#who-had-it-first) |

## Overview

The areas 1/4, 1/9, 1/16, ... of the squares with sides 1/2, 1/3, 1/4, ... add up to π²/6 − 1, about 0.645. In 1968 Meir and Moser asked whether all these squares fit into one rectangle of
exactly that area. There is no room to spare: in the end every gap has to be filled.

A square of that area does not work, because its side is 0.803 and the first two squares already need 1/2 + 1/3 = 0.833. For a rectangle, computers came very close: Paulhus (1998) needed only
about a thousand-millionth more area than the sum. Tao (2022) showed that squares with sides 1/n^t fit perfectly for every t between 1/2 and 1, if one starts late enough; t = 1 is the question
of Meir and Moser.

**This page shows that the answer is yes.** What it does not show: which shapes of rectangle are possible. The proof gives one, 1.00858 wide and 0.63945 high.

## The statement as printed

The paper of 1968 could not be opened from the machines used here. The question is quoted from A. Joós (arXiv:2212.04121, page 1):

> Meir and Moser originally noted that since ∑ 1/i² = π²/6 − 1 (i from 2 on), it is reasonable to ask whether the set of squares with sides of length 1/2, 1/3, 1/4, … can be packed into a rectangle of area π²/6 − 1.

Tao's paper ([arXiv:2202.03594](https://arxiv.org/abs/2202.03594)) says "into a square" at this place; for a square the answer is no, for the reason above.

## What is proved

There are positive numbers a and b with a·b = π²/6 − 1 and, for every n ≥ 2, a square of side 1/n with sides parallel to the axes inside [0, a] × [0, b], such that no two of these squares share
an interior point. The value of a is 50429/50000.

## Idea of the proof

**Rows.** Put squares side by side in a free strip that is only a little higher than they are. Above each square a very thin gap is left, and at the end of the strip a small piece. A thin gap is a new
strip: much later, when the squares have become small enough, it is filled in the same way. So nothing is ever lost, provided that there are always enough squares of the right size for the strips that are due.

**The load.** The strips that are due at some moment ask for a certain share of the squares of that moment. This share is the *load*, and it must stay below 1 for ever. In the long run the thin gaps ask for about
3/4 of the squares; all other effects together stay below the rest. The squares that nobody asks for go into the *reservoir*, one large free box.

**Even spreading.** The load must be below 1 not only on average but in every narrow range of sizes. For this each square's place is first chosen as a fraction, evenly over sixteen neighbouring ranges, and then a
rounding lemma turns the fractions into true places with a small error everywhere at once.

**The start.** The argument needs a start in which the load is already spread evenly and the reservoir is large. It is found by computer: the first 1,998 squares by a random search with exact sides, and the others up to number 2³³ − 1 in rows
and in staggered grids. The load is then at most 0.8354, and 0.87 is allowed.

The full argument is in [`PROOF.md`](PROOF.md).

## How it was checked

**There is no machine check of the proof as a whole.** The start consists of more than eight thousand million squares, too many for Lean's kernel to go through one by one. A shorter start, and the written
part, are being put into Lean; this is not finished.

What was done instead:

- The written part (Sections 1 to 8) was read line by line by a separate session that did not write it, with every constant computed again. It found no gap.
- The 51 inequalities between numbers are checked with exact fractions by [`code/scalar_bounds.py`](code/scalar_bounds.py).
- In the start every test "does this square fit?" is made with whole numbers and rounding to the safe side. A small separate program checks the four conditions that the written part needs.
- The programs were written from a plain description by a session that had seen no other program for this or for the twin question. The whole start was run several times, with the same result to the last digit. An earlier
  program of ours, written separately, reached a different start that also meets all the conditions; the reviewing session ran that one again.

## Who had it first

**Letian Cheng**, who posted a proof on 24 December 2026, with the rectangles 1 × (π²/6 − 1) and 1/2 × 2(π²/6 − 1). It uses the same method, that of the paper on the twin question. The proof on this page was
finished and read by a second session on the same day, before that one was found.

**What is new here, compared with the paper on the twin question:** the check that every step also holds for squares, the first 1,998 squares with their exact sides, the way the gaps are chosen and long thin boxes are cut, and the
programs. The method is that paper's.

**What was searched**, on 24 December 2026, the last time just before this page was published: arXiv; OpenAlex, DataCite and Zenodo; GitHub (repositories, code, commits, issues and pull requests); and the public collections of
machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), among them `hexagonmath.org` and `1337isnot1337/solved-conjectures`; general web searches.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The question | Meir and Moser, J. Combin. Theory 5, 126–134 | 1968 |
| A rectangle whose area is larger by 1/1244918662 | Paulhus, J. Combin. Theory Ser. A 82, 147–157; a gap in the proof was found by Joós and repaired by Grzegorek and Januszewski | 1998 |
| Squares of side 1/n^t, for 1/2 < t < 1, from a late start | Tao, [arXiv:2202.03594](https://arxiv.org/abs/2202.03594) | 2022 |
| Rectangles 1/n × 1/(n+1) from a very late start | Jiang, [arXiv:2609.28791](https://arxiv.org/abs/2609.28791) | 2026 |
| **The twin question:** all rectangles 1/n × 1/(n+1), n ≥ 1, fill the unit square. The proof here follows this one | math-project-lean, [harmonic-rectangle-packing](https://github.com/math-project-lean/harmonic-rectangle-packing) | 12 December 2026 |
| Squares of side 1/n from n = 3·10⁸ on | J. Li, Hexagon 2612.03287, withdrawn by its author after the paper above | 17 December 2026 |
| **This question:** the squares 1/2, 1/3, ... fill the rectangles 1 × (π²/6 − 1) and 1/2 × 2(π²/6 − 1) | Letian Cheng, [harmonic-squares](https://github.com/LetianCheng-Math/harmonic-squares) | 24 December 2026 |

A statement of both questions in Lean, without a proof, was proposed for [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/11254) on 22 December 2026.

**Not readable:** the paper of 1968 itself. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`PROOF.md`](PROOF.md): the proof, complete.
- [`code/`](code/README.md): the start. `trace.txt` lists the places of the squares 2 to 1999; the programs replay it, place the squares up to 2³³ − 1, and check the conditions.
- [`result.json`](result.json): the data for the catalogue.
