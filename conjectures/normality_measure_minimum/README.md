# The smallest normality measure of a binary sequence of length N has order log N (the gap of 2006)

**Theorem.** There are constants c, C > 0 such that, for all large N, every sequence of N zeros and ones has normality measure at least c·log N, and some
sequence of N zeros and ones has normality measure at most C·log N.

**The whole proof is checked in Lean.** The normality measure is Mauduit and Sárközy's (1997). Alon, Kohayakawa, Mauduit, Moreira and Rödl proved in 2006
that the smallest value lies between about ½·log₂ N and 3N^(1/3)(log N)^(2/3), and asked to close the gap. Aistleitner (2013) brought the upper bound down
to c·(log N)². This page removes the last logarithm, so the order is log N. The best constant is not known. The proof is short. It was found with Claude,
which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "The smallest normality measure of a binary sequence has order log N", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/normality_measure_minimum>.

| | |
|---|---|
| Kind | Full resolution (a proof), up to the constant factor |
| Outcome | Proved: the smallest normality measure of N binary digits is between c·log N and C·log N; in Lean c = 1/32 and C = 12 (natural logarithm, N ≥ 16) |
| Source | N. Alon, Y. Kohayakawa, C. Mauduit, C. G. Moreira and V. Rödl, ["Measures of pseudorandomness for finite sequences: minimal values"](https://web.math.princeton.edu/~nalon/PDFS/minima1.pdf), Combin. Probab. Comput. 15 (2006), the gap in (13); C. Aistleitner, ["Normal numbers and normality measure"](https://arxiv.org/abs/1302.1919), Combin. Probab. Comput. 22 (2013) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 540 lines of Lean in 5 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with both papers by a separate session that did not write it (24 December 2026). It says what they define and ask |
| New? | Fairly sure for the upper bound; the lower bound is of 2006. See [is it new?](#is-it-new) |

## Overview

Take a sequence of N zeros and ones. If it looks random, every short word, such as 011, should start in its first M places about M/8 times,
for every M. The *normality measure* of the sequence is the largest error of this kind, over all words of length up to log₂ N and all M.
A random sequence has normality measure of order √N. How small can it be?

Not 0: a long run of zeros has to start somewhere, or be missing, and either way some count is off by a multiple of log N. In 2006 Alon,
Kohayakawa, Mauduit, Moreira and Rödl proved this lower bound, found a sequence with measure about N^(1/3), and asked to close the gap. In 2013
Aistleitner used a construction of normal numbers by Levin (1999) to get c·(log N)². **This page shows that the same kind of sequence has measure
at most C·log N, so the lower bound of 2006 gives the right order.**

## The statement as printed

Alon, Kohayakawa, Mauduit, Moreira and Rödl (2006), section 1.2, where N(E_N) is the normality measure of a sequence E_N in {−1, 1}^N:

> (13) (1/2 + o(1)) log₂ N ≤ min_{E_N ∈ {−1,1}^N} N(E_N) ≤ 3N^(1/3) (log N)^(2/3)
>
> for all large enough N. It would be interesting to close the rather wide gap in (13).

Aistleitner (2013) improved the upper bound to c·(log N)², "by this means solving the problem of the asymptotic order of the minimal value of
the normality measure up to a logarithmic factor". That also answered Problem 17 of the 2006 paper (is the minimum larger than N^α for some α > 0?) with
no; the theorem here gives the same answer.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: there are real c, C > 0 such that for all large N, every `E : List Bool` of length N has
`c * Real.log N ≤ normalityMeasure E`, and some `E` of length N has `normalityMeasure E ≤ C * Real.log N`.

Choices made in reading the source:

- A sequence is a list of N booleans; the symbols are names only, so {0, 1} and {−1, 1} give the same measure.
- `T E M X` counts the n with 0 ≤ n < M where the word X starts in E. A window that would run past the end is not counted, as in the source.
- The measure is the supremum of |T(E, M, X) − M/2^k| over 1 ≤ k with 2^k ≤ N, words X of length k, and 1 ≤ M with M + k ≤ N + 1. This is
  the maximum of the source: it is attained for N ≥ 2.
- The logarithm is natural; the order does not depend on the base. The proof gives c = 1/32 and C = 12 for N ≥ 16.

[`Checks.lean`](Checks.lean) tests the definitions on small sequences.

## Idea of the proof

**Lower bound.** This is the argument of the 2006 paper (Proposition 16(ii), with the better constant ½). Let k be about ½·log₂ N. If the word of k
zeros never starts, its count is 0 instead of about √N. If it starts at place n, then from M = n to M = n + k the count of the word 0 grows by k
and its expected count by k/2, so one of the two errors is at least k/4.

**Upper bound.** Let m be a power of two with log₂ N < m ≤ 2 log₂ N. Write words X(0), X(1), ... of length m one after another, where digit i of
X(n) is the sum modulo 2 of the binary digits n_j of n with binom(i + j, j) odd. This is one block of Levin's normal number. Fix a word W of length
k ≤ log₂ N and look at the windows that start at one offset i inside the words.

- If the window lies inside one word, the k digits at offsets i to i+k−1 of X(n), for 2^k consecutive n in one aligned group, take every value
  once: this is the exactness of Pascal's triangle modulo 2.
- If the window runs from X(n−1) into X(n), group it by the *second* word X(n). The end of X(n−1) depends only on n modulo a power of two
  (binom(i + j, j) is even for i, j < m ≤ i + j), and the start of X(n) then fixes the rest of n modulo 2^k. So again W appears exactly once
  in each aligned group of 2^k values of n.

So each of the m offsets contributes an error of at most 2, and the unfinished last word at most m: the measure is at most 3m ≤ 6 log₂ N.

That every word appears equally often in aligned groups, when each group is read as a circle, is Becher and Carton's (2018). Used as it stands,
each group is off by up to about 2k at its ends and a prefix has about log N groups, which gives (log N)² again. Grouping the crossing windows by
their second word is what removes those errors. For intervals of numbers instead of single words the errors do add up (Hofer and Larcher), so
this says nothing new about the discrepancy of normal numbers.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh normality_measure_minimum --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=normality_measure_minimum  result : Claim  (Claim as defined in conjectures/normality_measure_minimum/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 56d93c3d412691da   proof sha256: d14058a1aa302ee0   files:Statement Digits Windows Upper Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Digits.lean`](Digits.lean) | rows of Pascal's triangle modulo 2 that vanish k times in a row are zero; the even corner | steps 1 and 2 |
| [`Windows.lean`](Windows.lean) | each word once in every aligned group, for windows inside a word and across the end of one; the count in groups | steps 3 and 4 |
| [`Upper.lean`](Upper.lean) | the error of one offset, at most 2; the sequence, and its measure, at most 3m | step 5 |
| [`Proof.lean`](Proof.lean) | the lower bound, and `theorem result : Claim` | lower bound |

## Is it new?

**Fairly sure, for the upper bound C·log N.** No upper bound better than c·(log N)² was found anywhere, and no claim of one. The lower bound is the one
of 2006.

**What was searched**, on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 2006, 2007 and 2013, and those of Becher and Carton and of Hofer and Larcher (OpenAlex, Semantic Scholar), by title;
  arXiv, zbMATH Open, DataCite and Hexagon, by topic;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), among them `1337isnot1337/solved-conjectures`;
- general web searches.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The normality measure | Mauduit and Sárközy | 1997 |
| Lower bound (½ + o(1)) log₂ N; a sequence with measure 3N^(1/3)(log N)^(2/3) | Alon, Kohayakawa, Mauduit, Moreira and Rödl | 2006 |
| Upper bound c·(log N)², from Levin's normal number | Aistleitner | 2013 |
| The sequence: Levin's normal number with small discrepancy | Levin | 1999 |
| Every word equally often in aligned groups of Levin's blocks, read as circles | Becher and Carton, [arXiv:1805.03713](https://arxiv.org/abs/1805.03713), Proposition 7 | 2018 |
| The errors for intervals | Hofer and Larcher, [arXiv:2205.01566](https://arxiv.org/abs/2205.01566), [arXiv:2211.04212](https://arxiv.org/abs/2211.04212) | 2022 |

**Not searched, or not readable:** Gyarmati's survey of measures of pseudorandomness (2013), the papers of Mauduit and Sárközy (1997) and Levin
(1999) in full, MathSciNet. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean), [`Digits.lean`](Digits.lean), [`Windows.lean`](Windows.lean) and
  [`Upper.lean`](Upper.lean): the proof. [`Checks.lean`](Checks.lean): tests of the definitions.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/normmeas.c`](code/normmeas.c): computes the normality measure of one block exactly (2.25, 5.25, 12.25 for m = 4, 8, 16).
- [`result.json`](result.json): the data for the front page.
