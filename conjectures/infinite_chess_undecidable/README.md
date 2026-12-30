# Chess on an endless board is undecidable (Stanley's question, 2010)

**Theorem.** There is no algorithm that takes a position of finitely many ordinary chess pieces on the endless board Z × Z, with White to move, and tells whether White can force checkmate.

**The whole theorem is checked in Lean.** Richard Stanley asked in 2010 whether such an algorithm exists. Brumleve, Hamkins and Schlicht proved in 2012 that "mate in at most n moves" can be decided for every given n, and conjectured that the question without a limit on the number of moves is undecidable "and indeed, not even arithmetic".
The theorem proves the first half of that sentence.

**Matthew Bolan and Andreas Tsevas proved this earlier, independently and with a different construction.** They also prove the second half, that the question is not even arithmetic, which is not proved here. See [is it new?](#is-it-new)

The proof was found with Claude, which also wrote the Lean version.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 25 December 2026: [doi:10.5281/zenodo.25661266](https://doi.org/10.5281/zenodo.25661266). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Chess on an endless board is undecidable", conjecture-proofs, 25 December 2026, [doi:10.5281/zenodo.25661266](https://doi.org/10.5281/zenodo.25661266).

| | |
|---|---|
| Kind | Full |
| Outcome | Answered: no such algorithm exists |
| Source | R. Stanley, "Decidability of chess on an infinite board", [MathOverflow 27967](https://mathoverflow.net/questions/27967/decidability-of-chess-on-an-infinite-board) (2010); D. Brumleve, J. D. Hamkins and P. Schlicht, "The mate-in-n problem of infinite chess is decidable", [arXiv:1201.5597](https://arxiv.org/abs/1201.5597) (2012), last section |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the sources by a separate session that did not write it (25 December 2026). That session had made some of the pieces of the position |
| New? | Found independently, but Bolan and Tsevas had a proof earlier. See [is it new?](#is-it-new) |

## Overview

Put finitely many chess pieces on a board without edges. White is to move. Can White force checkmate, whatever Black does?

If White has to do it in at most n moves, a computer can always answer, for every position and every n. This is the theorem of Brumleve, Hamkins and Schlicht, and it is not obvious, since a queen on an endless board has endlessly many moves. But if there is no limit on the number of moves, no published work said whether a method exists that always gives the right answer.

**This page shows that there is none.** Every computer program can be turned into a chess position such that White can force mate exactly if the program stops. By Turing's theorem no algorithm tells which programs stop, so none tells who wins.

The positions are very large but quite uniform. Black's king walks through the corridors of a huge building of blocked pieces. White pushes him along with checks, and the distances of two White queens, which may be very far away, are the two numbers that the program works with.
Black needs no good moves at all: he threatens mate in one the whole time, so White loses the thread as soon as he plays anything but a check.

![The last corridor of the building](corridor.png)

*The last corridor. Black's king, in the red circle, is pushed along the red line. Every check comes from a white knight that jumps out of the wall, and leaves the king one square. At the lower end the next square is closed, and it is mate.*

## The question as printed

Stanley (2010):

> Is chess with finitely many men on an infinite board decidable? In other words, given a position on an infinite board (say Z × Z, though now pawn promotion is not possible) with finitely many men, say with White to move, is there an algorithm to determine whether White can checkmate Black (or prevent Black from checkmating White) against any Black defense?

Brumleve, Hamkins and Schlicht (2012), last section:

> Although we have proved that the mate-in-n problem is decidable, we conjecture that the general winning-position problem is undecidable and indeed, not even arithmetic.

B. Poonen's survey ["Undecidable problems: a sampler"](https://arxiv.org/abs/1204.0299) (2012), section 14.2, lists the question as open.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). A position is a finite list of pieces, each with its colour and its square in Z × Z. `Claim` says: there is no computable function f from such lists to true or false that is right on every proper position, that is, with f(l) = true exactly if White wins from l.
"Computable" is Mathlib's notion of a computable function. "Proper" means that no two pieces stand on the same square, each side has exactly one king, and Black is not in check (White is to move). On other lists f may do what it likes, so the theorem is the stronger for it.

The rules are those of Brumleve, Hamkins and Schlicht:

- pieces move and capture as usual; pawns go one square forward (White's up, Black's down) and capture diagonally;
- there is no last row, so there is no promotion; and there is no first double step, no capture en passant and no castling;
- nobody may leave their own king in check; if Black has no legal move, it is checkmate when he is in check and a draw otherwise;
- a game that never ends is a draw. So White wins only if mate comes after finitely many moves, whatever Black does.

`WhiteWins` is defined by exactly this: White has a legal move after which Black is in check or can move, and White wins after every legal answer.

**What is not proved.** The conjecture that the question is "not even arithmetic" is stronger, and this page does not prove it; [Bolan and Tsevas](https://arxiv.org/abs/2612.44167) do. In the positions built here White wins in a way that leaves Black a single answer to every check, and such wins alone cannot be that complicated. Stanley's words in brackets, whether White can prevent Black from checkmating him, are a second question; with White to move it is not answered here. Nothing is said about chess with promotion or with other pieces.

[`Examples.lean`](Examples.lean) proves two small facts that would fail if the rules were written down wrongly: a position with a mate in one is a win for White, and with two bare kings White never wins.

## Idea of the proof

**White must check at every move.** White's own king is walled in, far away from everything else, and a black knight can mate him at any moment. So every move of White that is not a check loses at once. White has only two queens, knights and some pawns.

**Corridors.** Black's king stands in a narrow corridor of black pieces and pawns. White knights stand hidden in its walls, two or three steps apart. When a knight jumps out with check, the king has exactly one square to go to, and the next knight stands ready there. So the king is pushed along a path that was drawn beforehand.
Corridors can turn, cross an open line, join, and fork; at a fork White chooses the way.

**Two queens are two numbers.** One queen rests very far up on an open column, the other very far down on another open column. In special rooms the king has to be pushed over such a column. There a queen comes from far away with check, goes on along open rows and diagonals, each time with check, and rests again at the end, a fixed distance nearer or farther than before.
So the distances of the queens are two counters, to which White can add 1 or from which he can take 1. A single white pawn, far out on an open row, stops the queen on this path except when her counter is 0. That is a test for zero.

**A program made of rooms.** With two counters, loops and tests for zero any computation can be done (Minsky's machines). Here a program becomes a fixed finite list of rules "b·q + r becomes a·q + s", and White chooses which rule to use. The building is a tower: floors of only 16 kinds, stacked on top of each other, one above the other for every rule. If the numbers reach the final value, the last floor is a mate.
Only the starting distance of one queen depends on the input. All the rest of the position is the same for all questions about one program.

**Black is safe otherwise.** The hard part is to show that White has nothing better. In every corridor and room he can also give other checks, take pieces, or bring the wrong queen. The walls have to be chosen so that after each of these checks Black can either get back to the drawn path with everything as before, or reach a place where White has no check left.
These walls were found by computer. A solver for logical formulas (SAT) proposed all squares of a wall at once, a second program played White against it, and every leak it found went back to the solver as a new condition.

**How Lean checks it.** Lean proves once and for all that a finite test on windows of 32 × 32 squares around the king is enough: far queens are seen there only as lines on which one of them may appear. For each of the 16 floors there is a table of the positions that can occur there, 15,254 in all, with an answer of Black to every possible check of White,
and a list of White's moves along the drawn path. There are 6,786 different windows with Black's answers. Lean's kernel goes through all of them.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run on 25 December 2026 (`tools/check_lean.sh infinite_chess_undecidable --trusted-ref main`), printed:

```
ACCEPTED  slug=infinite_chess_undecidable  result : Claim  (Claim as defined in conjectures/infinite_chess_undecidable/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 25b45b2e9849f9df   proof sha256: 6aacf0b5cd10d2b6   files:Statement ... Proof (303 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The list of the 303 files is shortened here. The run took 50 minutes on a computer with 4 processors and 16 GB of memory, with up to four files at once. It used a newer version of the checker than the one in this repository; the new one makes the same tests, but on several files at once. (`REVIEW.md` in the last line is the review file of the repository where the work was done.)

The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only; the finite checks are done by the kernel itself. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

One file after the other, as the checker here works, it takes about two and a half hours. This is longer than the time limit of the automatic check on GitHub, so there the proof is only compiled, and the [second checker](../../docs/verification.md#a-second-checker-not-leans-own) has not been run on it.

## Is it new?

**Found independently, but not the first proof.** Matthew Bolan and Andreas Tsevas proved the same theorem before us, with a different construction, and they prove more: deciding who wins is Π¹₁-complete, so it is not even arithmetic, which is the second half of the conjecture.
Their preprint, "A Counter Machine in Infinite Chess with Finitely Many Pieces", is [on arXiv](https://arxiv.org/abs/2612.44167) since 28 December 2026, and was first [public on GitHub](https://github.com/mjtb49/ChessMinskyWebsite) on 26 December. They write there that they began in the summer of 2023, that a version of the construction was complete by February 2024, and that Bolan gave a talk on it at the University of Toronto.
We did not know of it when this page was published on 25 December 2026; Bolan told us on 26 December, in answer to an email.

The two constructions are different. In theirs a white queen runs through pipes made of pawns, three far black queens hold the numbers, and the kings hardly move. Here Black's king walks through corridors, and two far white queens hold the numbers. As far as we know, this page has the first proof that is checked in Lean.

What else was known before, and where ideas of this proof were seen first:

- That mate in n can be decided is the theorem of Brumleve, Hamkins and Schlicht (2012).
- **The plan is close to one that Itai Bar-Natan sketched in 2014** on [MathOverflow 63423](https://mathoverflow.net/questions/63423/checkmate-in-omega-moves), with the colours exchanged: mate in one is threatened, so the other side has to give check for ever; the king is driven along a trail; two far queens are the two counters, and going from lines to diagonals doubles and halves them. He said that the positions were missing. They are worked out here, with the proof that nothing leaks.
- The idea to use far pieces as the counters of a machine is older still. Tsuyoshi Ito (2010) pointed, in a comment on Stanley's question, to an argument in a chess forum that makes undecidability probable. domotorp (2011) described a machine with two counters in an answer there, and said that the configurations of pieces it needs were missing.
  Andreas Tsevas (2023, on the page of Bar-Natan's sketch) worked out a finite position with a very long win (game value ω²).
- M. Bolan and A. Tsevas, "Universality of infinite chess" ([arXiv:2602.14277](https://arxiv.org/abs/2602.14277), 2026), show that positions with **infinitely** many pieces can be as complicated as any open game. Finite positions are not covered.
- B. Ling, [Turing-Complete-Chess](https://github.com/bling05/Turing-Complete-Chess) (December 2026), lets a chess king compute on an endless board, but White has a mate in one there, so the question who wins stays easy.
- J. Farebrother, [inf-chess-tc](https://github.com/joefarebrother/inf-chess-tc) (2024), has an informal argument for chess in three dimensions with many kings.

Before publishing, we found no proof for finite positions on 24 and 25 December 2026 in arXiv, OpenAlex, zbMATH, Zenodo, GitHub, Hexagon, MathOverflow, a general web search and the catalogues of results found with AI.

## Files

| File | What it holds |
|---|---|
| [`Statement.lean`](Statement.lean) | the rules and `Claim` |
| [`Proof.lean`](Proof.lean) | the 16 floors put together, and `theorem result : Claim` |
| [`Examples.lean`](Examples.lean) | two small facts that test the rules |
| [`Programs.lean`](Programs.lean), [`Rules.lean`](Rules.lean), [`TowerGame.lean`](TowerGame.lean) | every program as a list of number rules, and the game of the tower without chess |
| [`Window.lean`](Window.lean), [`Checks.lean`](Checks.lean), [`Step.lean`](Step.lean), [`Plans.lean`](Plans.lean), [`Forced.lean`](Forced.lean) | a window of 32 × 32 squares, all checks that White can give in it, Black's plans and White's |
| [`Box.lean`](Box.lean) | White's king, and the threat of mate |
| [`Queen.lean`](Queen.lean), [`Place.lean`](Place.lean), [`Kinds.lean`](Kinds.lean), [`Stage.lean`](Stage.lean), [`Spot.lean`](Spot.lean), [`Reach.lean`](Reach.lean), [`Zero.lean`](Zero.lean) and others | where the far queens can be, and what a window shows of them |
| [`Table.lean`](Table.lean), [`Maze.lean`](Maze.lean), [`Black.lean`](Black.lean) | Black is safe in the whole tower if the tables of the floors are right |
| [`Legs.lean`](Legs.lean), [`White.lean`](White.lean), [`Ways.lean`](Ways.lean), [`Road.lean`](Road.lean) | White's way through the tower |
| [`Build.lean`](Build.lean), [`Whole.lean`](Whole.lean), [`Answer.lean`](Answer.lean) | the board of the tower; White wins exactly if the program stops; the claim |
| `Fast*.lean`, [`Floor.lean`](Floor.lean), [`Join.lean`](Join.lean) | faster versions of the finite tests, proved to give the same answer |
| `FPlan0.lean` to `FPlan67.lean`, [`FLib.lean`](FLib.lean) | Black's answers for the 6,786 windows |
| `Fmid*.lean`, `FT*.lean`, `FF*.lean` | the 16 floors: picture, table, White's ways |
| [`programs/`](programs/README.md) | the floors as plain text, and the programs that drew them and wrote the Lean files |
