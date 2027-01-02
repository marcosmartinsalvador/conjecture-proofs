# The Oberwolfach problem for any number of tables: a seating plan exists if the tables have 44 seats on average, or at least 23 each

**Theorem.** Let F be a disjoint union of any number of cycles, of any lengths of at least 3, with n
vertices in all. If the average length is at least 44, or if every length is at least 23, then the
complete graph on n vertices (minus a perfect matching when n is even) splits into copies of F.

**The whole proof is checked in Lean. This settles two large classes of the Oberwolfach problem, not the
whole problem** (G. Ringel, 1967): can n people dine at round tables of given sizes, night after night, so
that every two of them sit next to each other exactly once? Known before: up to [four tables](../oberwolfach_many/),
every n up to 100 by computer, every sufficiently large n without a bound, and several infinite families
(see [is it new?](#is-it-new)). Still open: many tables of which some are small. The proof and its Lean version
were produced by OpenAI's GPT-6.3 Astra, then checked and reviewed with Claude.

**Read:** [what is proved](#what-is-proved) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [the construction in words](PROOF.md) · [is it new?](#is-it-new)

**Archived copy.** Zenodo, version 1 of 22 December 2026: [doi:10.5281/zenodo.25907945](https://doi.org/10.5281/zenodo.25907945). This page is the current version.

**How to cite.** Marcos Martín Salvador, "The Oberwolfach problem for any number of large tables", conjecture-proofs, 22 December 2026, [doi:10.5281/zenodo.25907945](https://doi.org/10.5281/zenodo.25907945).

| | |
|---|---|
| Kind | Partial. Two sufficient conditions, for any number of tables. The Oberwolfach problem for every list of tables stays open |
| Outcome | Proved: for every nonempty list of integers of at least 3 with sum n, whose average is at least 44 or whose smallest entry is at least 23, the complete graph $`K_n`$ (n odd), or $`K_n`$ minus a perfect matching (n even), splits into 2-factors that each consist of cycles of exactly these lengths |
| Source | The Oberwolfach problem of G. Ringel (1967), extended to even n by C. Huang, A. Kotzig and A. Rosa (1979), as stated by T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle", Discrete Math. 347 (2024), [arXiv:2306.12713](https://arxiv.org/abs/2306.12713), page 1 |
| Machine check | **Checked in Lean: both conditions, for odd and even n, with no other hypotheses** (22 December 2026). See [machine check](#machine-check) |
| Review | A Claude session that wrote none of the proof ran the checker, compared the Lean statement with the source (with test files of its own), ran the programs again and searched for earlier solutions. The description of the construction in words ([`PROOF.md`](PROOF.md)) was not reviewed line by line in its final form |
| New? | Neither condition was found anywhere. Many of the cases were known: partly anticipated. See [is it new?](#is-it-new) |

## Overview

[The page on three tables](../oberwolfach_three/#overview) introduces the problem. In short: one evening is a
*2-factor* of the complete graph $`K_n`$, a set of cycles (the tables) that together pass through every vertex
once, and the question is whether the edges of $`K_n`$ can be split into copies of one given 2-factor. For even n
every person misses exactly one other, so a perfect matching is left out. The answer is expected to be yes, with
four known exceptions: tables of sizes 3, 3; 4, 5; 3, 3, 5; and 3, 3, 3, 3. For every sufficiently large n a plan
exists, by proofs that build nothing and give no bound on "large"; for every n up to 100 plans were found by
computer. Specialists wrote on 18 December 2026 that the problem "is still open" (A. Lacaze-Masmonteil and
T. Traetta, [arXiv:2612.30204](https://arxiv.org/abs/2612.30204)).

**What this page settles.** Any number of tables, in two cases:

- **44 seats on average.** Single tables may be as small as 3. For example, four tables of 3 and one of 208, or
  a thousand tables of any sizes with 44,000 seats in all.
- **At least 23 seats at every table.** For example, tables of 23, 24, 25, 26 and 27, or any mixture of tables of 23
  and 24.

Both are explicit constructions, with no "sufficiently large" in them. The program
[`construct.py`](construct.py) prints the plan.

**What it does not settle.** Lists whose average is below 44 and that contain a table of fewer than 23 seats. There the
problem stays open for five or more tables and more than 100 people, apart from the families listed under
[is it new?](#is-it-new) and, since 24 December 2026, tables of 3 and 4 in any mixture, which have [a page of their own](../oberwolfach_3_4/). As lists go these are the majority, since most ways of dividing n people have many
small tables. (The folder is called `oberwolfach_full` because the work in it aims at the whole problem.)

**Who did what.** OpenAI's GPT-6.3 Astra found the construction, wrote the Lean proof, the programs in this folder and the
description in [`PROOF.md`](PROOF.md), on 21 and 22 December 2026. A Claude session that had written none of it then
ran the checker, compared the Lean statement with the source, tested the seating plans with a program of its own and
searched for earlier work, on 22 December 2026. This page and the files in [`checkers/`](checkers/) were written
with Claude.

## The statement as printed

T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle",
[arXiv:2306.12713v2](https://arxiv.org/abs/2306.12713) (Discrete Math. 347 (2024)), page 1:

> Let $K_v^*$ denote the complete graph $K_v$ if $v$ is odd, or $K_v$ minus the edges of a
> 1-factor $I$ if $v$ is even. Given any 2-regular graph $F$ of order $v$, the Oberwolfach
> problem $OP(F)$ asks for a decomposition (i.e., a partition of the edge set) of $K^*_v$
> into copies of $F$.

In other words than the paper's: a 2-regular graph is a disjoint union of cycles; a 1-factor is a perfect matching.

## What is proved

**Theorem** (`result : Claim`, checked by Lean). Let F be the disjoint union of cycles of lengths $`l_1, \dots, l_t`$, with
t ≥ 1 and every $`l_i \ge 3`$, and let $`n = l_1 + \dots + l_t`$. Then OP(F) has a solution, that is, $`K_n`$ (n odd) or
$`K_n`$ minus a perfect matching (n even) is the edge-disjoint union of copies of F, in each of these two cases:

1. n ≥ 44t;
2. $`l_i \ge 23`$ for every i.

**What `Claim` says.** The diners are the numbers 0, …, n − 1. A table is the list of its diners in order round the table,
a night is a list of tables, and `sizes` is the list of the lengths. From [`Statement.lean`](Statement.lean):

```lean
def Seating (sizes : List ℕ) (t : Night) : Prop :=
  t.map List.length = sizes ∧ t.flatten.Perm (List.range (sizes.sum))

def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

def OP (sizes : List ℕ) : Prop :=
  let n := sizes.sum
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating sizes t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

def Average44 : Prop := ∀ sizes : List ℕ, sizes ≠ [] → (∀ d ∈ sizes, 3 ≤ d) →
    44 * sizes.length ≤ sizes.sum → OP sizes

def Minimum23 : Prop := ∀ sizes : List ℕ, sizes ≠ [] → (∀ d ∈ sizes, 23 ≤ d) → OP sizes

def Claim : Prop := Ober.Average44 ∧ Ober.Minimum23
```

(The line breaks in the last definitions are ours.) This is the statement of
[the three-table page](../oberwolfach_three/#what-is-proved), which explains it line by line, with a list of sizes in place of
three numbers. The definitions of a table's pairs of neighbours (`circle`, `sides`) and of the matching are identical. In
short: every night has exactly the given tables and seats every diner once; nobody is left out for odd n, and for even n
everybody misses exactly one other; no pair of neighbours occurs twice; and two diners are neighbours on some night exactly
when they are not matched.

Reading choices, the same as there: the sizes come in any order, and every night lists its tables in that order; the
statement asks for some perfect matching to be left out, and any other can be reached by renaming the diners; the number of
nights is written into the statement, though the rest implies it. The file also defines notions that only the helper
lemmas use; `Claim` does not refer to them.

## Idea of the proof

This outline follows GPT-6.3 Astra's description of the construction, [`PROOF.md`](PROOF.md). The argument that is checked is
the Lean proof.

**What is kept from three and four tables.** One night is designed and then rotated: the diners sit in two rows of
m = ⌊(n − 1)/2⌋, with one or two left over, and shifting both rows gives the other nights. The plan is valid as soon as the
first night uses every possible difference exactly once. The first night is made of a long *strip*, in which two paths run
side by side, and a bounded *end graph* that closes them. Lengthening the strip by one step adds 16 people.

**What is new: a strip that carries any number of tables.** In the earlier strips every edge went from one direction of
travel to the other, so a table closed inside a strip had an even number of seats. Now the paths move at four velocities, and
tables of either parity can be closed inside. The strip is cut into *pieces*. In a *pass* the two paths run through; in a *turn*
the two paths on the left are joined to each other, and so are the two on the right, which closes one table and starts the
next. For every remainder modulo 16 there is a turn, so the place where a table ends can be chosen seat by seat. Every piece
uses exactly the differences that its steps of the strip are due, so pieces can be put one after the other in any order.
One finite list of pieces and end graphs then serves every list of tables.

**Average 44.** A small table does not fit between two turns. Instead it is a separate cycle inside a pass or a turn, and the
two paths of that piece lend their seats to a larger table, its host. A host can carry small tables as long as it has seats to
spare. Counting shows that an average of 44 is enough for all small tables to find a host; the expensive small sizes travel
in pairs.

**Every table at least 23.** Here there may be no large table to act as host. The sizes are sorted and read one at a time, while the
proof keeps track of how far the paths stick out after the last few turns. Only finitely many situations can occur, a program
lists them, and in each of them every possible next size can be placed. From size 32 on a plain turn always works. Eight short
lists of tables fail the general method and get plans of their own.

**How Lean proves it.** The general statements (rotation, the strip, the counting, the induction over the list of tables) are
proved as theorems. The finite data (pieces, end graphs, costs, the situations of the last paragraph) are written into 67 of the 95 Lean
files, and Lean's kernel evaluates the checks on them. No external program is trusted, and no native code is used. The last
section of [`PROOF.md`](PROOF.md) says which Lean file holds which step.

## Machine check

**The whole theorem is checked in Lean.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run by the
reviewing session on 22 December 2026, in the repository where the work was done, on the Lean files that are copied here
unchanged (`tools/check_lean.sh oberwolfach_full --trusted-ref main --require-sandbox`), and printed:

```
ACCEPTED  slug=oberwolfach_full  result : Claim  (Claim as defined in conjectures/oberwolfach_full/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 6c829ae4a563f0f4   proof sha256: 154d4d8c916ebccd   files:Statement ... Proof (95 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 23 minutes; the list of files is shortened here. The checker's fingerprint differs from the one on the other pages
because that repository had a newer version of it; the version here accepted the same files on GitHub on the same day. (`REVIEW.md` in the last line is the review file of the
repository where the work was done; what it found is summarised on this page.) The output says that the kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the problem says is a judgement, made by reading [`Statement.lean`](Statement.lean) against the source; see
[how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof. A Claude session that wrote none of the
Lean files compared it with the source and with the statements of the three-table and four-table pages, which other
sessions had checked before. It found that `OP` says what the problem says, for both parities of n. It also wrote two tests:

- [`checkers/statement_sanity.lean.txt`](checkers/statement_sanity.lean.txt) uses the statement file alone. Lean accepts in it
  that `Claim` unfolds to the two conditions above; that two tables of 3 have **no** plan in the sense of the statement; explicit
  plans for 3, 3, 3, 4 (13 diners) and 3, 3, 4, 4 (14 diners); and that nights with the tables in the wrong order or a diner
  seated twice are refused.
- [`checkers/independent_check.py`](checkers/independent_check.py) contains a line-by-line copy of the Lean definitions in
  Python and, separately, the definition of the source written with sets of edges. They agree on 150 correct plans and
  on 900 deliberately damaged ones.

**The programs.** The Python files in this folder are GPT-6.3 Astra's, unchanged; they use two programs of
[the three-table folder](../oberwolfach_three/). Run again in the review ([output](checkers/output.txt)): `verify.py`,
`verify_carriers.py` and `verify_windows.py` repeat the finite checks of the construction outside Lean; `check_exports.py`
builds the 67 data files of the Lean proof again and finds them identical; `test_plans.py` prints and checks 86,714 plans with n
up to 150 and 176 larger ones. In addition the edge-set test of the review, which shares no code with the author's
checker, found 2,601 plans correct, for random lists under the two conditions with 23 to 2,378 people and up to 51
tables. These programs test finitely many lists; the theorem rests on the Lean proof.

To run the Lean checker, see [the front page](../../README.md#check-them-yourself). To run the programs (Python 3.11 or later,
standard library only):

```bash
cd conjectures/oberwolfach_full
python3 construct.py 23 24 25 26 27        # the 62 nights for tables of 23, 24, 25, 26 and 27
python3 verify.py                          # strips, pieces, end graphs
python3 verify_carriers.py                 # pieces that carry small tables
python3 verify_windows.py                  # the case of at least 23 seats
python3 test_plans.py                      # several minutes
python3 check_exports.py                   # the data in the Lean files
python3 checkers/independent_check.py . 40 # the test written for the review
```

## Is it new?

**Neither condition was found anywhere. Many of the cases were already known, so the grade is "partly anticipated".**

**Already known.**

- **Every sufficiently large n, without a construction.** S. Glock, F. Joos, J. Kim, D. Kühn and D. Osthus, "Resolution of the
  Oberwolfach problem", J. Eur. Math. Soc. 23 (2021); P. Keevash and K. Staden (2022); D. Y. Kang, A. Methuku and P. Oviedo,
  [arXiv:2612.21546](https://arxiv.org/abs/2612.21546) (December 2026). These proofs give no value for "large enough".
- **Every n up to 100, by computer.** P. Adams and D. Bryant (2006); A. Deza, F. Franek, W. Hua, M. Meszka and A. Rosa (2010);
  F. Salassa, G. Dragotto, T. Traetta, M. Buratti and F. Della Croce (2021); M. Meszka (2024).
- **One very long table.** T. Traetta (2024, the source quoted above, Theorem 1.2): one table longer than a bound that grows
  exponentially with the number of tables of odd size. Every list of that theorem has an average of at least 44, so it is
  contained in the theorem here. The same paper announces a bound that is linear in the other lengths ("A linear lower bound
  for the solvability of the Oberwolfach problem", in preparation). We found no text of it. It may overlap with the first condition
  for lists with one long table. Also A. Burgess, P. Danziger and T. Traetta (2022), when the other tables are even
  or come in equal pairs.
- **All sizes even** (R. Häggkvist 1985; D. Bryant and P. Danziger 2011), and **all sizes equal** (B. Alspach,
  P. Schellenberg, D. Stinson and D. Wagner 1989; D. Hoffman and P. Schellenberg 1991).
- **Two tables** (T. Traetta 2013), and [three](../oberwolfach_three/) and [four](../oberwolfach_many/), on earlier pages here.
- **Special values of n**, for (almost) any tables: D. Bryant and V. Scharaschkin (2009); B. Alspach, D. Bryant, D. Horsley,
  B. Maenhaut and V. Scharaschkin (2016).

**New, as far as searched.** An explicit condition on the sizes alone that covers lists with any number of tables, odd sizes and
different sizes included, for every n.

**What was searched** (22 December 2026, twice, the second time after the proof was complete). arXiv, OpenAlex, zbMATH Open and
Zenodo; the titles of 151 papers that cite the 19 closest ones; GitHub (code, repositories, commits, issues and pull requests); talks
announced up to December 2026; Google Scholar and the web; the public collections and registries of machine-found proofs listed in
[docs/prior-art.md](../../docs/prior-art.md). Nothing has either condition. The existence proof for large n of Kang, Methuku and
Oviedo has a Lean version too; like the paper, it gives no value for "large". The statement of the whole problem (for odd n) in
`google-deepmind/formal-conjectures` is still marked open.

**What could not be read.** The older texts named on [the three-table page](../oberwolfach_three/#is-it-new), MathSciNet and
Semantic Scholar.

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from the two conditions.
- [`AllAverage.lean`](AllAverage.lean) and [`Minimum.lean`](Minimum.lean): the two conditions. The other 91 Lean files are helpers
  and data; the last section of [`PROOF.md`](PROOF.md) is a guide to them. All are GPT-6.3 Astra's, unchanged.
- [`PROOF.md`](PROOF.md): the construction in words, by GPT-6.3 Astra.
- Programs and data (GPT-6.3 Astra's, unchanged): `construct.py` (prints a plan) with `layout.py`, `inventory.py`, `carriers.py`,
  `paired.py` and `windows.py`; `verify.py`, `verify_carriers.py`, `verify_windows.py` and `test_plans.py`; `check_exports.py`,
  `lean_data.py`, `lean_tiles.py`, `lean_caps.py`, `lean_fares.py` and `lean_windows.py` (build the data in the Lean files);
  and the data files `*.jsonl` and `uniform48.json`.
- [`checkers/`](checkers/): the tests written for the review, with saved output.
- `result.json`: the data behind this result's entry in the catalogue.
