# The Oberwolfach problem with four tables: a seating plan exists for every size except 3, 3, 3, 3

**Theorem.** Let a, b, c, d ≥ 3 and n = a + b + c + d. The complete graph on n vertices
(minus a perfect matching when n is even) splits into copies of the union of four disjoint
cycles of lengths a, b, c and d, except when all four lengths are 3, where it does not.

**The whole proof is checked in Lean, both directions.** This is the case of four tables of
the Oberwolfach problem (G. Ringel, 1967): can n people dine at round tables of given sizes,
night after night, so that every two of them sit next to each other exactly once? Two tables
were settled in 2013, and three on [an earlier page here](../oberwolfach_three/). For four
tables many cases were known before: every n up to 100 by computer, every sufficiently large
n without a bound, and several infinite families (see [is it new?](#is-it-new)). For five
or more tables [two large classes](../oberwolfach_full/) are settled and the rest is open. The
proof and its Lean version were produced by OpenAI's GPT-6.3 Astra, then checked and reviewed
with Claude.

**Read:** [what is proved](#what-is-proved) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [the construction in words](PROOF.md) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "The Oberwolfach problem with four tables", conjecture-proofs, 22 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/oberwolfach_many>.

| | |
|---|---|
| Kind | Full resolution of the four-table case. For five or more tables, [a later page](../oberwolfach_full/) settles two large classes; the rest is open |
| Outcome | Proved: for all integers 3 ≤ a ≤ b ≤ c ≤ d and n = a + b + c + d, the complete graph $`K_n`$ (n odd), or $`K_n`$ minus a perfect matching (n even), splits into 2-factors that each consist of four cycles of lengths a, b, c, d, except when all four are 3, where no such splitting exists |
| Source | The Oberwolfach problem of G. Ringel (1967), extended to even n by C. Huang, A. Kotzig and A. Rosa (1979), as stated by T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle", Discrete Math. 347 (2024), [arXiv:2306.12713](https://arxiv.org/abs/2306.12713), page 1; here the case of four cycles |
| Machine check | **Checked in Lean: the whole statement, both directions, with no hypotheses** (22 December 2026). See [machine check](#machine-check) |
| Review | A Claude session that wrote none of the proof ran the checker, compared the Lean statement with the source (with test files of its own), ran the programs again and searched for earlier solutions. The description of the construction in words ([`PROOF.md`](PROOF.md)) was not reviewed line by line |
| New? | A solution for every size: found nowhere. Many cases were known: partly anticipated. See [is it new?](#is-it-new) |

## Overview

[The page on three tables](../oberwolfach_three/#overview) introduces the problem. In short:
one evening is a *2-factor* of the complete graph $`K_n`$, a set of cycles (the tables) that
together pass through every vertex once, and the question is whether the edges of $`K_n`$ can
be split into copies of one given 2-factor. For even n every person misses exactly one other,
so a perfect matching is left out. The answer is expected to be yes, with four known
exceptions: tables of sizes 3, 3; 4, 5; 3, 3, 5; and 3, 3, 3, 3. For every sufficiently large
n a plan exists, by proofs that build nothing and give no bound on "large"; for every n up to
100 plans were found by computer. Specialists wrote on 18 December 2026 that the problem "is
still open" (A. Lacaze-Masmonteil and T. Traetta,
[arXiv:2612.30204](https://arxiv.org/abs/2612.30204)).

**This page settles four tables.** For any four sizes of at least 3, not all equal to 3, there
is a plan, given by one explicit construction. The program [`four.py`](four.py) prints it. Of
the four known exceptions, the only one with four tables is the last, and the proof that it
has no plan is part of the theorem.

**Who did what.** OpenAI's GPT-6.3 Astra found the construction, wrote the Lean proof, the
programs in this folder and the description in [`PROOF.md`](PROOF.md), on 12 and 13 December
2026. A Claude session that had written none of it then ran the checker, compared the Lean
statement with the source, tested the seating plans with a program of its own and searched
for earlier work, on 21 and 22 December 2026. This page and the files in
[`checkers/`](checkers/) were written with Claude.

## The statement as printed

T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle",
[arXiv:2306.12713v2](https://arxiv.org/abs/2306.12713) (Discrete Math. 347 (2024)), page 1:

> Let $K_v^*$ denote the complete graph $K_v$ if $v$ is odd, or $K_v$ minus the edges of a
> 1-factor $I$ if $v$ is even. Given any 2-regular graph $F$ of order $v$, the Oberwolfach
> problem $OP(F)$ asks for a decomposition (i.e., a partition of the edge set) of $K^*_v$
> into copies of $F$.

In other words than the paper's: a 2-regular graph is a disjoint union of cycles; a 1-factor
is a perfect matching. The same paper lists the cases known to have no solution; the only one
with four cycles is F made of four triangles. No paper we read prints the case of four cycles
as a numbered conjecture; what is proved here is the answer everybody expected, in full.

## What is proved

**Theorem** (`result : Claim`, checked by Lean). Let 3 ≤ a ≤ b ≤ c ≤ d be integers, let
n = a + b + c + d, and let F be the disjoint union of cycles of lengths a, b, c and d. Then
OP(F) has a solution, that is, $`K_n`$ (n odd) or $`K_n`$ minus a perfect matching (n even)
is the edge-disjoint union of copies of F, **if and only if** (a, b, c, d) ≠ (3, 3, 3, 3).

**What `Claim` says.** [`Statement.lean`](Statement.lean) has 51 lines and imports two files
of Mathlib about lists. The diners are the numbers 0, …, n − 1. A table is the list of its
diners in order round the table, and a night is a list of tables. (The file calls the fourth
size `w`.)

```lean
def Seating (a b c w : ℕ) (t : Night) : Prop :=
  t.map List.length = [a,b,c,w] ∧ t.flatten.Perm (List.range (a+b+c+w))

def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

def OP (a b c w : ℕ) : Prop :=
  let n := a+b+c+w
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating a b c w t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

def Classification : Prop :=
  ∀ a b c w : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c ≤ w →
    (OP a b c w ↔ ¬ (a = 3 ∧ b = 3 ∧ c = 3 ∧ w = 3))

def Claim : Prop := Ober.Classification
```

This is the statement of [the three-table page](../oberwolfach_three/#what-is-proved), which
explains it line by line, with a fourth size and the other exception. The definitions of a
table's pairs of neighbours (`circle`, `sides`) and of the matching are identical. In short:
every night has exactly four tables of the given sizes and seats every diner once; nobody is
left out for odd n, and for even n everybody misses exactly one other; no pair of neighbours
occurs twice; and two diners are neighbours on some night exactly when they are not matched.

Reading choices, the same as there: the sizes are sorted, which loses nothing; the statement
asks for some perfect matching to be left out, and any other can be reached by renaming the
diners; the number of nights is written into the statement, though the rest implies it.

## Idea of the proof

This outline follows GPT-6.3 Astra's description of the construction, [`PROOF.md`](PROOF.md).
The argument that is checked is the Lean proof.

**What is kept from three tables.** One night is designed and then rotated: the diners sit in
two rows of m = ⌊(n − 1)/2⌋, with one or two left over, and shifting both rows gives the other
nights. The plan is valid as soon as the first night uses every possible difference exactly
once. For large n the first night is made of two long *strips*, in which paths run side by
side, turn round and come back, and of a bounded *end graph* that joins the paths into closed
tables. Lengthening a strip makes n grow by 16, and the place where a path turns round decides
which table gets the new seats.
[The page on three tables](../oberwolfach_three/#idea-of-the-proof) says more.

**What is new.** With three tables, each strip shares its length between two of them. Four
tables need more freedom. Now two growing tables use the same strip at the same time, each
getting four of the new edges per step; when one of them turns back, the other gets all eight.
There are three turns, each at a place that can be moved, and together with the total length
that gives four numbers to choose, one for each table.

**Every four sizes are reached.** Sorted sizes are divided into three regions, according to
how the third compares with the first two. In each region the sizes are combinations of four
basic directions. A finite search shows that every combination is reached by one of 53,424
*growth rules* (an end graph, strip pieces, and how the four tables grow) or by one of a list
of plans for small sizes. This leaves no upper limit on n: each rule covers infinitely many
sizes.

**The exception.** For four tables of three there are 12 diners and five nights. The first
night can be fixed, the possible second nights are reduced by renaming the diners, and an
exhaustive search shows that no plan can be completed. (This was known.)

**How Lean proves it.** The general statements (rotation, the strips and their turns, the
growth of the end graphs, the covering argument) are proved as theorems. The finite data are
written into the Lean files as numbers, and Lean's kernel evaluates the checks on them: 3,773
cases with n up to 45, the 53,424 growth rules, and the certificates that cover all 81,920
residue classes of sizes. No external program is trusted, and no native code is used.
Section 6 of [`PROOF.md`](PROOF.md) says which Lean file holds which step.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker
([`tools/check_lean.sh`](../../tools/check_lean.sh), the same file here as in the repository
where the work was done) was run there by the reviewing session on 22 December 2026, on the
Lean files that are copied here unchanged (`tools/check_lean.sh oberwolfach_many --trusted-ref main
--require-sandbox`), and printed (the list of files is shortened here):

```
ACCEPTED  slug=oberwolfach_many  result : Claim  (Claim as defined in conjectures/oberwolfach_many/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 431d41de2c150ec2   proof sha256: a7415c48a8182356   files:Statement ... Proof (253 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 7 hours and 6 minutes. The proof's author had obtained the same verdict, with the same fingerprints, on 13
December. (`REVIEW.md` in the last line is the review file of the repository where the work was
done; what it found is summarised on this page.) The check is long because the certificate
data are very large: 253 Lean files, about 678,000 lines, compiled once and then replayed
through Lean's kernel in a fresh process. The output says that the kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the problem
says is a judgement, made by reading [`Statement.lean`](Statement.lean) against the source;
see [how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof. A
Claude session that wrote none of the Lean files compared it with the source and with the
statement of the three-table page, which had been checked before by another session. It found
that it says what the problem says, for both parities of n. It also wrote two tests:

- [`checkers/statement_sanity.lean.txt`](checkers/statement_sanity.lean.txt) uses the statement
  file alone. Lean accepts in it, among other things, explicit plans for 3, 3, 3, 4 (13
  diners) and 3, 3, 4, 4 (14 diners) in the sense of the statement, and that nights with the
  tables in the wrong order or a diner seated twice are refused.
- [`checkers/statement_mirror.py`](checkers/statement_mirror.py) contains a line-by-line copy of
  the Lean definitions in Python and, separately, the definition of the source written with
  sets of edges. On 418 correct plans both accept; on 2,508 deliberately damaged ones they
  give the same answer every time.

**The programs.** The Python files in this folder are GPT-6.3 Astra's, unchanged; they use two
programs of [the three-table folder](../oberwolfach_three/). Run again in the review:
`finite.py` (40,376 plans, all sizes with n from 13 to 76), `verify.py`, `cover.py` and
`exception_four.py` repeat the finite checks of the construction outside Lean;
`lean_data.py` and `lean_cover.py --full` regenerate the data sections of the Lean files and
find them identical; `test_four.py` passes on every quadruple with n from 77 to 100 (92,075 plans, plus 4
regression and 100 random cases) and `replay.cpp` replays 603,178 plans with n from 101 to 150. In addition `checkers/statement_mirror.py` tested the plans
printed by `four.py` with the edge-set definition of the review, which shares no code with the
author's checker: every four sizes with n from 13 to 52 and with n from 101 to 108
([output](checkers/output/sweep_101_108.txt)), and 400 random larger ones. These programs test
finitely many sizes; the theorem for all sizes rests on the Lean proof.

To run the Lean checker, see [the front page](../../README.md#check-them-yourself); allow
about seven hours for this result. GitHub's automatic check only compiles it, because a job
there may not run that long. To run the programs (Python 3.11 or later, standard library
only):

```bash
cd conjectures/oberwolfach_many
python3 four.py 3 5 7 90             # the 52 nights for tables of 3, 5, 7 and 90
python3 finite.py                    # every four sizes with n <= 76
python3 verify.py                    # strip pieces, end graphs, growth rules
python3 cover.py                     # every four sizes are reached
python3 exception_four.py            # no plan for 3, 3, 3, 3
python3 checkers/statement_mirror.py
python3 checkers/known_cases.py      # the count of cases known before
```

## Is it new?

**A plan for every four sizes: found nowhere. Much of the statement was already known, so the
grade is "partly anticipated".**

**Already known.**

- **Every sufficiently large n, without a construction.** S. Glock, F. Joos, J. Kim, D. Kühn
  and D. Osthus, "Resolution of the Oberwolfach problem", J. Eur. Math. Soc. 23 (2021);
  P. Keevash and K. Staden (2022). These proofs give no value for "large enough", so they
  could not be joined to the computer results below. A sharper theorem of the same kind is
  D. Y. Kang, A. Methuku and P. Oviedo, [arXiv:2612.21546](https://arxiv.org/abs/2612.21546)
  (December 2026).
- **Every n up to 100, by computer.** P. Adams and D. Bryant (2006); A. Deza, F. Franek,
  W. Hua, M. Meszka and A. Rosa (2010); F. Salassa, G. Dragotto, T. Traetta, M. Buratti and
  F. Della Croce (2021); M. Meszka (2024).
- **No plan for 3, 3, 3, 3.** One of the exceptions listed in all the papers above.
- **All sizes even** (R. Häggkvist 1985; D. Bryant and P. Danziger 2011), and **all sizes
  equal** (B. Alspach, P. Schellenberg, D. Stinson and D. Wagner 1989; D. Hoffman and
  P. Schellenberg 1991).
- **One very long table.** T. Traetta (2024, the source quoted above); A. Burgess, P. Danziger
  and T. Traetta (2022), when the other tables are even or come in equal pairs.
- **Special values of n**, for (almost) any tables: D. Bryant and V. Scharaschkin (2009);
  B. Alspach, D. Bryant, D. Horsley, B. Maenhaut and V. Scharaschkin (2016).
- **Three tables**, all sizes: [the earlier page here](../oberwolfach_three/), by the same
  author, whose method is extended.

**New, as far as searched.** Plans for all four sizes at once. By a rough count from the
general results above as we read them ([`checkers/known_cases.py`](checkers/known_cases.py)),
about 85 per cent of all choices of four sizes with n between 101 and 200 are covered by none
of them (1,964,535 of 2,300,436), and so it goes on up to the unknown point where the
existence proofs take over. The count does not include papers on special small families, which
were not looked up. Also new, as far as we found: a machine-checked proof of any infinite part
of the problem with four unequal tables.

**What was searched** (21 and 22 December 2026, three searches, the last on the day this page
was written). arXiv (all 30 papers with the phrase "Oberwolfach problem", and "four
tables"); OpenAlex (74 works since 2024, and every work citing the papers of Glock and others,
Meszka, and Traetta); zbMATH Open; MathOverflow and Mathematics Stack Exchange; Zenodo; GitHub
(code, repositories, issues and pull requests); the public collections and registries of
machine-found proofs listed in [docs/prior-art.md](../../docs/prior-art.md) and several others.
Nothing claims the four tables in full. The nearest: a pull request in
`Okidoki9903/unsolved-science` (number 3629) with plans for three tables at n = 101 and 103,
and Left to Solve (`lefttosolve2/open-math-agents`), which has reductions of the whole problem
and a Lean proof for one table, and says that the rest is open. The statement of the
whole problem (for odd n) in `google-deepmind/formal-conjectures` is still marked open.

**What could not be read.** The older texts named on
[the three-table page](../oberwolfach_three/#is-it-new), Google Scholar and MathSciNet.

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from the existence part and the
  exception.
- The other 251 Lean files (GPT-6.3 Astra's, unchanged). Section 6 of [`PROOF.md`](PROOF.md)
  says what each holds. Most are data: `Orders*` (small sizes), `AllSeeds*` (growth rules),
  `FarPart*`, `MiddlePart*` and `NearPart*` (the certificates that every size is reached).
- [`PROOF.md`](PROOF.md): the construction in words, by GPT-6.3 Astra, with its guide to the
  Lean files.
- Programs and data (GPT-6.3 Astra's, unchanged): `four.py` (prints a plan), `finite.py` with
  `starters.txt` (small sizes), `pieces.jsonl`, `frames.txt` and `rules.txt` (strip pieces, end
  graphs, growth rules), `verify.py`, `cover.py`, `exception_four.py`, `test_four.py`,
  `replay.cpp`, `lean_data.py`, `lean_rules.py` and `lean_cover.py` (regenerate the data in the
  Lean files).
- [`checkers/`](checkers/): the tests written for the review, with saved output.
- `result.json`: the data behind this result's row on the front page.

The folder is called `oberwolfach_many` because the work aims at any number of tables. What is
proved for five or more tables is on [a page of its own](../oberwolfach_full/).
