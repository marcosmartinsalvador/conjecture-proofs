# The Oberwolfach problem for tables of 3 and 4: a seating plan always exists, except for 3, 3 and 3, 3, 3, 3

**Theorem.** Let a, b ≥ 0 and n = 3a + 4b. The complete graph on n vertices (minus a perfect matching when n is
even) splits into copies of the union of a disjoint 3-cycles and b disjoint 4-cycles, except for (a, b) = (2, 0) and
(4, 0), where it does not.

**The whole proof is checked in Lean, both directions.** This is the Oberwolfach problem (G. Ringel, 1967) for
tables of 3 and 4 seats: can n people dine at a round tables of 3 and b of 4, night after night, so that every two of
them sit next to each other exactly once? For other small tables the problem stays open. Known before: every n up to 100 by computer,
every sufficiently large n without a bound, and several families (see [is it new?](#is-it-new)). The construction for
n ≥ 193 was found by OpenAI's GPT-6.3 Astra; the plans for smaller n and the Lean proof were made with Claude.

**Read:** [what is proved](#what-is-proved) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [the proof in words](PROOF.md) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "The Oberwolfach problem for tables of 3 and 4", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/oberwolfach_3_4>.

| | |
|---|---|
| Kind | Partial. The Oberwolfach problem is settled for all lists of cycle lengths 3 and 4, both directions. For other lists with many short cycles it stays open |
| Outcome | Proved: for all a, b ≥ 0 and n = 3a + 4b, the complete graph $`K_n`$ (n odd), or $`K_n`$ minus a perfect matching (n even), splits into 2-factors that each consist of a cycles of length 3 and b of length 4, except for (a, b) = (2, 0) and (4, 0), where no such splitting exists |
| Source | The Oberwolfach problem of G. Ringel (1967), extended to even n by C. Huang, A. Kotzig and A. Rosa (1979), as stated by T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle", Discrete Math. 347 (2024), [arXiv:2306.12713](https://arxiv.org/abs/2306.12713), page 1. For lengths 3 and 4: A. Shanmuga Vadivu and A. Muthusamy, "Cycle frames and the Oberwolfach problem", AKCE Int. J. Graphs Comb. 16 (2019), 83–95, [doi:10.1016/j.akcej.2018.06.008](https://doi.org/10.1016/j.akcej.2018.06.008) |
| Machine check | **Checked in Lean: the whole statement, both directions, with no hypotheses** (24 December 2026). See [machine check](#machine-check) |
| Review | The definitions in the Lean statement are GPT-6.3 Astra's and were compared with the source for [an earlier page](../oberwolfach_full/). `Claim` itself was compared with it by a separate Claude session that did not write it (24 December 2026). It says what the source asks, for lengths 3 and 4 |
| New? | A plan for all a and b was found nowhere. Many of the cases were known: partly anticipated. See [is it new?](#is-it-new) |

## Overview

[The page on three tables](../oberwolfach_three/#overview) introduces the problem. In short: one evening is a
*2-factor* of the complete graph $`K_n`$, a set of cycles (the tables) that together pass through every vertex
once, and the question is whether the edges of $`K_n`$ can be split into copies of one given 2-factor. For even n
every person misses exactly one other, so a perfect matching is left out. The answer is expected to be yes, with
four known exceptions: tables of sizes 3, 3; 4, 5; 3, 3, 5; and 3, 3, 3, 3.

Earlier pages here settle [three](../oberwolfach_three/) and [four](../oberwolfach_many/) tables of any sizes, and
[any number of tables](../oberwolfach_full/) if they have 44 seats on average or at least 23 each. What is missing there is
many small tables. **This page settles the two smallest sizes, in any mixture and any number**: a hundred tables of 3 and one of 4, one of
3 and a thousand of 4, and so on. Two of the four exceptions are of this kind, and the proof that they have no plan
is part of the theorem.

**What it does not settle.** Lists with an average below 44 that contain a table of 5 to 22 seats, or tables of 3 or 4 together with larger
ones. For five or more tables and more than 100 people they stay open, apart from known families.

**Who did what.** OpenAI's GPT-6.3 Astra found the construction for n ≥ 193 and 36 of its 72 finite pieces, on 22 and 23 December
2026. Claude found the other 36 pieces, which leave fewer cases to check, and the plans for all n ≤ 192, and wrote the
Lean proof, [`PROOF.md`](PROOF.md) and this page, on 24 December 2026.

## The statement as printed

T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle",
[arXiv:2306.12713v2](https://arxiv.org/abs/2306.12713) (Discrete Math. 347 (2024)), page 1:

> Let $K_v^*$ denote the complete graph $K_v$ if $v$ is odd, or $K_v$ minus the edges of a
> 1-factor $I$ if $v$ is even. Given any 2-regular graph $F$ of order $v$, the Oberwolfach
> problem $OP(F)$ asks for a decomposition (i.e., a partition of the edge set) of $K^*_v$
> into copies of $F$.

In other words than the paper's: a 2-regular graph is a disjoint union of cycles; a 1-factor is a perfect matching.
Shanmuga Vadivu and Muthusamy write OP(3ᵃ, 4ᵇ) for the case of this page, and solve it "with some restrictions on" a and b.

## What is proved

**Theorem** (`result : Claim`, checked by Lean). Let F be a disjoint union of cycles, each of length 3 or 4, with n
vertices in all. Then OP(F) has a solution, that is, $`K_n`$ (n odd) or $`K_n`$ minus a perfect matching (n even) is
the edge-disjoint union of copies of F, **if and only if** F is neither two nor four 3-cycles.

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

def Claim : Prop :=
  ∀ sizes : List ℕ, (∀ d ∈ sizes, d = 3 ∨ d = 4) →
    (Ober.OP sizes ↔ sizes ≠ [3,3] ∧ sizes ≠ [3,3,3,3])
```

All definitions are word for word those of [the page on any number of tables](../oberwolfach_full/#what-is-proved); only `Claim`
is different. In short: every night has exactly the given tables and seats every diner once; nobody is left out for odd n, and
for even n everybody misses exactly one other; no pair of neighbours occurs twice; and two diners are neighbours on some
night exactly when they are not matched.

Reading choices, the same as there: the sizes come in any order, and every night lists its tables in that order; the
statement asks for some perfect matching to be left out, and any other can be reached by renaming the diners; the number of
nights is written into the statement, though the rest implies it. The empty list counts as solvable: no diners, no nights.

## Idea of the proof

[`PROOF.md`](PROOF.md) has the details on one page.

**At least 193 people.** Think of groups of 12 points, and of triples of points from different groups, arranged in rows so that each row
covers everything outside one group exactly once and every two points of different groups are together in one
triple. This is a *Kirkman frame*, a classical object. Now replace every point by four people. A triple becomes
three parts of four people, and in four nights all pairs from different parts can meet, **either** at four tables of 3
a night **or** at three tables of 4 a night. This free choice for every triple gives the mixture of tables. What is
left is inside the groups of 48 people, together with 1 to 24 extra people who belong to every group. For that, 72
small plans were found by computer. For each number of extras there are three kinds of plan, with few, some more, or as many tables of 4 as
possible, and with the free choices they reach every a and b.

**At most 192 people.** There are 1,598 pairs (a, b), and [`plans.jsonl`](plans.jsonl) has a plan for each. Most are one or
two nights and a rotation of the diners that gives all the others.

**The two exceptions.** For two tables of 3 a short argument is enough. For four tables of 3 the first two nights can be renamed to one of a
few standard pairs, and an exhaustive search finds no way to go on. (Both were known.)

**How Lean proves it.** The general statements (counting, frames, the step from points to people, the choice of the kinds) are proved as theorems.
The frames, the 72 pieces and the 1,598 plans are written into the Lean files as numbers, and Lean's kernel evaluates the
checks on them. No external program is trusted, and no native code is used.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh))
was run on 24 December 2026 on the Lean files of this folder (`tools/check_lean.sh oberwolfach_3_4 --trusted-ref main
--require-sandbox`), and printed:

```
ACCEPTED  slug=oberwolfach_3_4  result : Claim  (Claim as defined in conjectures/oberwolfach_3_4/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: f1dc145123204472   proof sha256: 3a3f3e4faeb177de   files:Statement ... Proof (47 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 21 minutes; the list of files is shortened here. (`REVIEW.md` in the last line is the review file of the repository where the
work was done; what it found is summarised on this page.) A second checker that shares no code with Lean's kernel
([`scripts/second_checker.sh`](../../scripts/second_checker.sh)) accepted the same files on the same day. The output says that the kernel accepts `result : Claim` with the
three standard axioms only. Whether `Claim` says what the problem says is a judgement, made by reading
[`Statement.lean`](Statement.lean) against the source; see [how results are checked](../../docs/verification.md).

**Check of the statement.** The definitions are those of [the page on any number of tables](../oberwolfach_full/#machine-check), which has tests of
them in Lean and in Python. The second half of the theorem is one more test: a definition of `OP` that asked for too little would give 3, 3 or
3, 3, 3, 3 a plan.

**The programs** need Python 3.11 or later and nothing else.

```bash
cd conjectures/oberwolfach_3_4
python3 plans.py 3 5                       # the plan for 3 tables of 3 and 5 tables of 4 (at most 192 people)
python3 plans.py                           # checks all 1,598 plans, pair by pair
python3 fills.py                           # checks the 72 pieces for 193 people and more
python3 checkers/independent_check.py      # a second test of the 1,598 plans, with other code
```

The last one ([output](checkers/output.txt)) contains a line-by-line copy of the Lean definitions in Python and, separately, the definition of the source with one
bit for each pair of people. The two agree on 200 correct plans and on 1,000 deliberately damaged ones. These programs test finitely
many sizes; the theorem for all sizes rests on the Lean proof.

## Is it new?

**A plan for all a and b was found nowhere. Many of the cases were already known, so the grade is "partly anticipated".**

**Already known.**

- **Every sufficiently large n, without a construction.** S. Glock, F. Joos, J. Kim, D. Kühn and D. Osthus, "Resolution of the
  Oberwolfach problem", J. Eur. Math. Soc. 23 (2021); P. Keevash and K. Staden (2022); D. Y. Kang, A. Methuku and P. Oviedo,
  [arXiv:2612.21546](https://arxiv.org/abs/2612.21546) (December 2026). These proofs give no value for "large enough".
- **Every n up to 100, by computer.** P. Adams and D. Bryant (2006); A. Deza, F. Franek, W. Hua, M. Meszka and A. Rosa (2010);
  F. Salassa, G. Dragotto, T. Traetta, M. Buratti and F. Della Croce (2021); M. Meszka (2024).
- **Only tables of 3, or only tables of 4.** All sizes equal: B. Alspach, P. Schellenberg, D. Stinson and D. Wagner (1989); D. Hoffman
  and P. Schellenberg (1991).
- **One, two or three tables of 4.** H. Cao and X. Mi, "On the Oberwolfach problem OP(3ᵃ, sᵇ)", Util. Math. 85 (2011), 309–325.
- **One, two or three tables of 3.** X. Li and H. Cao, "Solutions to six classes of the Oberwolfach problem OP(4ᵃ, sᵇ)", Appl. Math. J. Chinese
  Univ. Ser. A 29 (2014), 303–309, for two and three; one is listed as known by Shanmuga Vadivu and Muthusamy.
- **Nearly all a and b with n ≡ 1, 2, 9 or 10 (mod 24).** Shanmuga Vadivu and Muthusamy (2019, quoted above), Theorems 6.6 and 6.7. Their
  construction also uses frames, whose triples and 4-cycles are mixed.
- **Special values of n**, for (almost) any tables: D. Bryant and V. Scharaschkin (2009); B. Alspach, D. Bryant, D. Horsley,
  B. Maenhaut and V. Scharaschkin (2016).
- **No plan for 3, 3 and for 3, 3, 3, 3.** Two of the four known exceptions.

**New, as far as searched.** All a and b at once, for every n. By a rough count from the results above as we read them
([`checkers/known_cases.py`](checkers/known_cases.py)), 896 of the 1,283 pairs (a, b) with n from 101 to 200 are covered by none of
them, and so it goes on up to the unknown point where the existence proofs take over.

**What was searched** (22 and 24 December 2026, the last time after the proof was complete). arXiv, OpenAlex, zbMATH Open and the
web; Zenodo (its own search on 21 December only); the titles and abstracts of combinatorics papers on arXiv from May to 24 December 2026; GitHub (code, repositories, commits, issues and
pull requests); the public collections and registries of machine-found proofs listed in
[docs/prior-art.md](../../docs/prior-art.md). The nearest in those is Left to Solve (`lefttosolve2/open-math-agents`), with Lean proofs for one table and
for equal tables of prime size p when n is a power of p. The statement of the whole problem (for odd n) in
`google-deepmind/formal-conjectures` was marked open when read on 21 December.

**What could not be read.** The full texts of Cao and Mi and of Li and Cao (their abstracts were read), the older texts named on
[the three-table page](../oberwolfach_three/#is-it-new), Google Scholar and MathSciNet.

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from the parts below.
- [`Large.lean`](Large.lean): n ≥ 193, from the frames (`Frames`, `Seed*`, `Design*`, `AllFrames`), the step from points to people (`Inflate`,
  `Assembly`) and the 72 pieces (`FillCheck`, `Fills*`, `AllFills`).
- [`AllPlans.lean`](AllPlans.lean): n ≤ 192, from `Plans*` (data) and the checks that read them (`Masks`, `Cert`, `Wheel`, `WheelSound`, `Written`, `Rows`).
- [`Exceptions.lean`](Exceptions.lean): no plan for 3, 3 and 3, 3, 3, 3 (with `Exclude`, `Relabel`, `Symmetry`, `Impossibility`, `Orbits`, taken from
  [the four-table proof](../oberwolfach_many/)).
- [`PROOF.md`](PROOF.md): the proof in words.
- Programs and data: `plans.py` with `plans.jsonl` and `blocks.json`; `fills.py` with `fills.jsonl`; `lean_plans.py`, which
  writes the Lean files with the plans.
- [`checkers/`](checkers/): the second test of the plans, with its output, and the count of cases known before.
- `result.json`: the data behind this result's entry in the catalogue.
