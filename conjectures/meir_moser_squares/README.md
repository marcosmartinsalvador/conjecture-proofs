# Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area (question of Meir and Moser, 1968)

**Theorem.** There is a rectangle of area π²/6 − 1 = 1/4 + 1/9 + 1/16 + ... that contains one square of side 1/n for every n ≥ 2, with
no two of the squares overlapping. So the squares cover the rectangle except for a set of area zero.

**The whole theorem is checked in Lean**, the first 8.6 thousand million squares included. Meir and Moser asked the question in 1968. **Letian Cheng was the first to post an answer**, a proof on paper for other rectangles, on
[24 December 2026](https://github.com/LetianCheng-Math/harmonic-squares). The proof here was found independently, by Claude, on the same day. As far as we know it is the first one that is machine-checked. Both follow,
step by step, the paper that settled the twin question, for rectangles 1/n × 1/(n+1), on
[12 December 2026](https://github.com/math-project-lean/harmonic-rectangle-packing). Which shapes of rectangle are possible stays open.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [who had it first](#who-had-it-first)

**How to cite.** Marcos Martín Salvador, "Squares of side 1/2, 1/3, 1/4, ... fill a rectangle of the same area", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/meir_moser_squares>.

| | |
|---|---|
| Kind | Known result: Letian Cheng posted an answer first, on 24 December 2026. Here is an independent proof, whole in Lean |
| Outcome | Answered: yes |
| Source | A. Meir and L. Moser, "On packing of squares and cubes", J. Combin. Theory 5 (1968), 126–134, as quoted by [A. Joós, "Perfect packing of squares", arXiv:2212.04121](https://arxiv.org/abs/2212.04121), page 1 |
| Machine check | Accepted in full by the [Lean checker](../../docs/verification.md); see [Machine check](#machine-check) |
| Review | A separate session that wrote none of it compared the Lean statement with the source (24 December 2026) |
| New? | The answer is not: see [who had it first](#who-had-it-first). The complete Lean proof is, as far as we could find |

## Overview

The areas 1/4, 1/9, 1/16, ... of the squares with sides 1/2, 1/3, 1/4, ... add up to π²/6 − 1, about 0.645. In 1968 Meir and Moser asked whether all these squares fit into one rectangle of
exactly that area. There is no room to spare: in the end every gap has to be filled.

A square of that area does not work, because its side is 0.803 and the first two squares already need 1/2 + 1/3 = 0.833. For a rectangle, computers came very close: Paulhus (1998) needed only
about a thousand-millionth more area than the sum. Tao (2022) showed that squares with sides 1/n^t fit perfectly for every t between 1/2 and 1, if one starts late enough; t = 1 is the question
of Meir and Moser.

**This page shows that the answer is yes.** What it does not show: which shapes of rectangle are possible. The Lean proof gives one, 0.898117 wide and 0.718096 high.

## The statement as printed

The paper of 1968 could not be opened from the machines used here. The question is quoted from A. Joós (arXiv:2212.04121, page 1):

> Meir and Moser originally noted that since ∑ 1/i² = π²/6 − 1 (i from 2 on), it is reasonable to ask whether the set of squares with sides of length 1/2, 1/3, 1/4, … can be packed into a rectangle of area π²/6 − 1.

Tao's paper ([arXiv:2202.03594](https://arxiv.org/abs/2202.03594)) says "into a square" at this place; for a square the answer is no, for the reason above.

## What is proved

`Claim` in [`Statement.lean`](Statement.lean) says: there are real numbers a, b > 0 with a·b = π²/6 − 1 and, for every n ≥ 2, a point (x(n), y(n)) such that

- the square with lower left corner (x(n), y(n)) and side 1/n lies inside [0, a] × [0, b];
- for any two different m, n ≥ 2 the squares of m and n lie on two sides of a vertical or of a horizontal line. They may touch, but share no interior point.

The sides of the squares are parallel to those of the rectangle. The statement does not speak of the part that is not covered; it has area zero, because the areas of the squares add up to that of the rectangle.
Some tests of the statement were made in Lean too. [`Sanity.lean`](Sanity.lean): the areas do add up to π²/6 − 1, and the same statement with a = b is false. [`checkers/`](checkers/README.md), by the session that compared the statement with the source: `Claim` is equivalent to the same sentence about sets of points (closed squares inside the closed rectangle, their interiors pairwise disjoint), and to the
statement `meir_moser_square_packing` that was proposed for [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/11254).

## Idea of the proof

**Rows.** Put squares side by side in a free strip that is only a little higher than they are. Above each square a very thin gap is left, and at the end of the strip a small piece. A thin gap is a new
strip: much later, when the squares have become small enough, it is filled in the same way. So nothing is ever lost, provided that there are always enough squares of the right size for the strips that are due.

**The load.** The strips that are due at some moment ask for a certain share of the squares of that moment. This share is the *load*, and it must stay below 1 for ever. In the long run the thin gaps ask for about
4/5 of the squares; all other effects together stay below the rest. The squares that nobody asks for are cut from a few large free boxes, the *columns*.

**Even spreading.** The load must be below 1 not only on average but in every narrow range of sizes. For this each square's place is first chosen as a fraction, evenly over sixteen neighbouring ranges, and then a
rounding lemma turns the fractions into true places with a small error everywhere at once. So: **after a good start, all the other squares fit** (`Extend.lean`).

**The start.** A good start places all squares up to number 2³³ − 1 and leaves only very thin strips, with the load at most 0.85, and one small box. Lean cannot look at eight thousand million squares one by one. The start
is therefore written with 1.4 million blocks of neighbouring numbers. A small machine, defined in `Check.lean`, puts the blocks into rows and staggered grids and keeps the account of the load for a whole block at a time. It is proved
in Lean that whatever this machine accepts is a real packing (`SoundStep.lean`), and Lean's kernel runs it on the start, in 102 parts.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker
([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 24 December 2026, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed (the list of files is shortened here):

```
ACCEPTED  slug=meir_moser_squares  result : Claim  (Claim as defined in conjectures/meir_moser_squares/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 0081a12461495058   proof sha256: 613d069b530ea49b   files:Statement ... Proof (165 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 54 minutes on a computer with 4 processors and 16 GB of memory, four files at a time. It used a newer version of the checker than the one in this repository; the new one makes the same tests, but on several files at once. With the one here, which takes one file after the other, expect several hours. (`REVIEW.md` in the last line is the review file of the repository where the work was done.)

The output says that the kernel accepts `result : Claim` with the three standard axioms only. The run of the machine is done by the kernel itself (`decide +kernel`); `native_decide`, which would trust compiled code, is not used and the
checker refuses it. Whether `Claim` says what the question says is a judgement, made by reading [`Statement.lean`](Statement.lean) against the source; see [how results are checked](../../docs/verification.md).

## Who had it first

**Letian Cheng**, who posted a proof on 24 December 2026, with the rectangles 1 × (π²/6 − 1) and 1/2 × 2(π²/6 − 1). It is a proof on paper with a computed start. It uses the same method, that of the paper on the twin question. Part of it is in Lean
too: two packings of the first 39 squares, and several of the estimates; the theorem on all squares is not. Our first proof, also on paper, was finished and read by a second session on the same day, before Letian Cheng's was found. Nothing here is taken from Letian Cheng's.

**What is new here, compared with the paper on the twin question:** that every step also holds for squares, with a start for them; the Lean proof; and, to make it possible, simpler forms of several steps (`PROOF.md` says which).
The method is that paper's.

**What was searched**, on 24 December 2026, the last time just before this page was published: arXiv; OpenAlex, DataCite and Zenodo; GitHub (repositories, code, commits, issues and pull requests); and the public collections of
machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), among them `hexagonmath.org` and `1337isnot1337/solved-conjectures`; general web searches. No other complete Lean proof was found.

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

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean): the statement, and the theorem `result : Claim`.
- "After a good start, all the other squares fit": `Geometry`, `Bins`, `Start`, `Frame`, `Rounding`, `Assign`, `Potential`, `Area`, `Theta`, `Cut`, `Window`, `Share`, `Round`, `Fills`, `Gaps`, `StageRows`, `Stage`, `Sums`, `Total`, `Extend`.
- The machine: `Check`, `Stop`. That it is right: `Moves`, `Sum`, `Grid`, `GridForm`, `Load`, `Table`, `SoundBasic` to `SoundWords`, `SoundGrid1` to `SoundGrid6`, `SoundStep`, `Final`, `Join`.
- The start: `Seed`, `Begin` (the squares 2 to 1999); `Tab`, `T0` to `T3`, `TabOk` (the table of the blocks); `P0` to `P101` (the parts); `S0` to `S6` (the states between them). These files are data written by programs, about 81 MB in all; GitHub shows only the small ones.
- [`PROOF.md`](PROOF.md): the same proof, written for people.
- [`Sanity.lean`](Sanity.lean), [`checkers/`](checkers/README.md): the tests of the statement described above.
- [`first_version/`](first_version/PROOF.md): the proof on paper that was on this page before the Lean proof was finished, with its programs. It has another start and another rectangle, 1.00858 wide and 0.63945 high.
- [`result.json`](result.json): the data for the catalogue.
