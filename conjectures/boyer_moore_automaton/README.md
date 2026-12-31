# The Boyer-Moore automaton can have exponentially many states (question of Knuth, Morris and Pratt, 1977)

**Theorem.** For every m ≥ 25 there is a pattern of m letters over a two-letter alphabet whose Boyer-Moore automaton has at least 2^(⌊(m − 25)/16⌋ + 1) states. So the largest number of states of the automaton, over all patterns of length m, grows exponentially in m.

**The whole theorem is checked in Lean.** Knuth, Morris and Pratt described this automaton in 1977, noted that it has fewer than 2^m states, and left open whether the largest number is exponential in m. Later authors called it unknown whether it is polynomial; experiments of 2009 suggested either a polynomial of degree 7 or an exponential.
The best constant in the exponent stays open. The proof was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "The Boyer-Moore automaton can have exponentially many states", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/boyer_moore_automaton>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Answered: yes, the largest number of states is exponential in the length of the pattern, already with two letters |
| Source | D. E. Knuth, J. H. Morris and V. R. Pratt, "Fast pattern matching in strings", [SIAM J. Comput. 6 (1977), 323–350](https://doi.org/10.1137/0206024), page 346 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says that the largest number of states is at least c^m for some c > 1 and all large m, and at most 2^m; about 660 lines of Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026). It says what the paper says. A program written from the paper's words alone gives exactly the 41 states of its Table 3 |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

To find a word in a long text, the Boyer-Moore search lays the word over the text and compares letters **from right to left**. After a mismatch it can often jump far ahead without reading everything in between. Many programs that search in texts work this way. But when it jumps, it forgets the letters it has already matched, and may read them again.

In the paper that made their own search method famous, Knuth, Morris and Pratt also looked at a Boyer-Moore search that **never forgets**. It keeps in mind which places of the current window are already known to agree with the pattern, always reads the rightmost place that it does not know, and jumps by the least amount that contradicts nothing it knows.
Such a search never reads a letter of the text twice. It can be written down as a finite machine, the *Boyer-Moore automaton*, with one state for each set of known places that can arise.

How big is the machine? There are 2^m sets of places in a window of length m, but few of them seem to arise. For the pattern `abacbaba` there are 41 states out of 256. For m different letters there are only m(m + 1)/2. So is the size a polynomial in m, or does it explode?

**It explodes.** There are patterns made of only two letters with exponentially many states. So for some patterns the machine is far too large to be written down, however cleverly it is built from its definition.

[`code/states.py`](code/states.py) builds the automaton straight from the definition. The largest sizes for two letters, over all patterns of length m:

| m | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| states | 12 | 20 | 30 | 42 | 57 | 83 | 106 | 155 | 196 |

## The statement as printed

Knuth, Morris and Pratt, page 346, about the number of states of this automaton for a pattern of length m:

> The number of states is always less than 2^m, and perhaps a much smaller upper bound is possible; it is unclear which patterns of a given length lead to the most states, and it does not seem obvious that this maximum number of states is exponential in m.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there are a constant c > 1 and an m₀ such that for every m ≥ m₀ some pattern of length m over a two-letter alphabet has at least c^m states; and no pattern of length m, over any alphabet, has more than 2^m states.

- **States.** A state is a set `K` of places of the window. `Step` is one step of the search: read a letter at the rightmost place outside `K`. If it fits, the place joins `K`. If it does not fit, or if now the whole pattern is matched, the pattern moves by the least s ≥ 1 that contradicts no known letter. `States` are the sets that can be reached from the empty set, for some text.
- **The explicit bound** 2^(⌊(m − 25)/16⌋ + 1) for m ≥ 25 is `lower` in [`Proof.lean`](Proof.lean). `Claim` uses c = 2^(1/32) and m₀ = 48, a rounder form of it.
- **Same automaton as in the paper.** The paper says that `abacbaba` has exactly 41 states. [`Checks.lean`](Checks.lean) proves this number for the definitions used here. The paper's m(m + 1)/2 for m different letters comes out as well (by computer, for m ≤ 8).
- **The text** may use the same letters as the pattern. More letters could only add states. The pattern of the proof is never matched completely in the part of the search that is used, so it does not matter what the search does after a match.
- Not proved: which patterns have the most states, and the best base. The experiments of 2009 suggest about 2^(0.4 m) if it is exponential; the bound here is about 2^(m/16).

## Idea of the proof

**Old marks forbid new marks.** Think of the places on the text where the right end of the pattern can stand. Let the last letter of the pattern be `b`, and suppose that the text has an `a` at every place that is read now. Then each stop of the search leaves a known `a` on the text, a *mark*. A mark at place r forbids every later stop e for which the pattern
has a `b` at distance e − r from its right end. So whether a mark is written depends on older marks, and the pattern decides which older ones count.

**A row of marks that copies itself.** The pattern has a few `b`s near its left end, about T from the right end, and a regular group of `b`s near its right end. Three or four letters `b`, `b`, … read at one stop, against the regular group, leave only one possible stop in each block of 8 places. Then, with the `b`s at distances T and T + 1, the stop in block j is made exactly
if the old mark in block j + 1 is *not* there. One such round copies a row of k + 1 marks, moved by one block and with "mark" and "no mark" exchanged. The last block is filled by the text: reading `b b b` leaves it empty, reading `b b a a` fills it.

**Any word can be written.** This is a shift register: in each round everything moves by one place and is negated, and one new bit comes in that the text chooses. After k + 1 rounds the k + 1 marks can spell any word of k + 1 bits. Different words are different states, so there are at least 2^(k+1), with a pattern of length 16k + 25.

The full argument, with the exact pattern, is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026 (`tools/check_lean.sh boyer_moore_automaton --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=boyer_moore_automaton  result : Claim  (Claim as defined in conjectures/boyer_moore_automaton/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 85320a2ca06e58db   proof sha256: 5a8dd2faa94ea511   files:Statement Text Run Round Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source says is a judgement made by reading [`Statement.lean`](Statement.lean) next to it.

| File | What it proves |
|---|---|
| [`Text.lean`](Text.lean) | the pattern, and the steps of the search told in places of the text |
| [`Run.lean`](Run.lean) | a run of stops where `a` is read; how a round starts |
| [`Round.lean`](Round.lean) | one round copies, moves and negates the marks; all words are reached; the count |
| [`Proof.lean`](Proof.lean) | the bound for every m, the bound 2^m from above, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the paper's example `abacbaba` has exactly 41 states; not used in the proof |

## Is it new?

**Fairly sure.** The searches found nobody who had settled this question.

**What was known.**

| Statement | Who | When |
|---|---|---|
| The automaton; fewer than 2^m states; 41 for `abacbaba`; m(m + 1)/2 for m different letters; the question | Knuth, Morris, Pratt | 1977 |
| The automaton in detail, how to build it, first bounds on its size | Baeza-Yates, Choffrut, Gonnet, [Algorithmica 12](https://doi.org/10.1007/BF01185428) | 1994 |
| No upper bound better than 2^m is known, except for a family of words | Lecroq, [Theoret. Comput. Sci. 92](https://doi.org/10.1016/0304-3975(92)90139-7), page 141 | 1992 |
| It is unknown whether the largest size is polynomial | Crochemore and Lecroq, handbook chapter ["Pattern matching and text compression algorithms"](https://cs.brown.edu/courses/csci1810/fall-2024/resources/4.pdf), page 60 | 1990s |
| Experiments: one class of two-letter patterns is conjectured to have at least of order m^6 states; the largest size could be of order m^7, or 2^(0.4 m) | Baeza-Yates, Bruyère, Delgrange, Scheihing, [Theoret. Comput. Sci. 410](https://doi.org/10.1016/j.tcs.2009.07.024) | 2009 |
| The number of configurations is conjectured to be polynomial | mentioned by Clément, Crochemore, Rindone, [STACS 2009](https://doi.org/10.4230/LIPIcs.STACS.2009.1825) | 2009 |

**What was searched**, on 31 December 2026, before and after the proof: arXiv, zbMATH, OpenAlex, GitHub, the public lists of results found with AI, web search, and the papers that cite those of 1994 and 2009. Two Zenodo queries never answered; DataCite, which covers Zenodo, was asked instead. Of the papers of 1994 and 2009 only the abstracts could be read.

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and the files named above: the Lean statement and proof
- [`PROOF.md`](PROOF.md): the proof in words
- [`code/states.py`](code/states.py): builds the automaton from its definition and counts the states (Python, a few seconds)
