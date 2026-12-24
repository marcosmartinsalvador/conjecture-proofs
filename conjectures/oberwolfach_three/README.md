# The Oberwolfach problem with three tables: a seating plan exists for every size except 3, 3, 5

**Theorem.** Let a, b, c ≥ 3 and n = a + b + c. The complete graph on n vertices (minus a
perfect matching when n is even) splits into copies of the union of three disjoint cycles
of lengths a, b and c, except when the lengths are 3, 3, 5, where it does not.

**The whole proof is checked in Lean, both directions.** This is the case of three tables of
the Oberwolfach problem (G. Ringel, 1967): can n people dine at round tables of given sizes,
night after night, so that every two of them sit next to each other exactly once? Two tables
were settled in 2013. For three tables many cases were known before: every n up to 100 by
computer, every sufficiently large n without a bound, and several infinite families (see
[is it new?](#is-it-new)). [Four tables](../oberwolfach_many/) are settled too, and [two large
classes](../oberwolfach_full/) of five or more; the rest is open. The proof and its Lean version
were produced by OpenAI's GPT-6.3 Astra, then checked and reviewed with Claude.

**Read:** [what is proved](#what-is-proved) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [the construction in words](PROOF.md) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "The Oberwolfach problem with three tables", conjecture-proofs, 13 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/oberwolfach_three>.

| | |
|---|---|
| Kind | Full resolution of the three-table case. Four tables are settled on [a later page](../oberwolfach_many/); for five or more, [two large classes](../oberwolfach_full/) are settled and the rest is open |
| Outcome | Proved: for all integers 3 ≤ a ≤ b ≤ c and n = a + b + c, the complete graph $`K_n`$ (n odd), or $`K_n`$ minus a perfect matching (n even), splits into 2-factors that each consist of three cycles of lengths a, b, c, except when (a, b, c) = (3, 3, 5), where no such splitting exists |
| Source | The Oberwolfach problem of G. Ringel (1967), extended to even n by C. Huang, A. Kotzig and A. Rosa (1979), as stated by T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle", Discrete Math. 347 (2024), [arXiv:2306.12713](https://arxiv.org/abs/2306.12713), page 1; here the case of three cycles |
| Machine check | **Checked in Lean: the whole statement, both directions, with no hypotheses** (13 December 2026). See [machine check](#machine-check) |
| Review | A Claude session that wrote none of the proof ran the checker, compared the Lean statement with the source (with test files of its own), ran the programs again and searched for earlier solutions. The description of the construction in words ([`PROOF.md`](PROOF.md)) was not reviewed line by line |
| New? | A solution for every size: found nowhere. Many cases were known: partly anticipated. See [is it new?](#is-it-new) |

## Overview

At a meeting, n people have dinner every evening at round tables. The tables have fixed
sizes that add up to n. Can the seats be assigned, evening after evening, so that over the
whole meeting every two people sit next to each other exactly once? Gerhard Ringel asked
this at a meeting in Oberwolfach in 1967, and it is known as the Oberwolfach problem.

In the language of graphs: one evening is a *2-factor* of the complete graph $`K_n`$, a set
of cycles (the tables) that together pass through every vertex once. The question is
whether the edges of $`K_n`$ can be split into copies of one given 2-factor. Each person
has two neighbours an evening and n − 1 people to meet, so n must be odd and the meeting
lasts (n − 1)/2 evenings. For even n the usual form of the problem (Huang, Kotzig and Rosa,
1979) lets every person miss exactly one other: the edges of $`K_n`$ minus a perfect
matching are split, in (n − 2)/2 evenings.

The answer is expected to be yes, with four known exceptions: tables of sizes 3, 3;
4, 5; 3, 3, 5; and 3, 3, 3, 3. A great deal is known. For every sufficiently large n a
plan exists, by proofs that build nothing and give no bound on "large" (Glock, Joos, Kim,
Kühn and Osthus 2021; Keevash and Staden 2022). For every n up to 100 plans were found by
computer. There are explicit plans when all tables have the same size, when all sizes are
even, and, since T. Traetta's paper of 2013, for any two tables. Beyond two tables only
special families were known. Traetta wrote in 2024: "no complete solution is known as soon
as F has 3 or more cycles."

**This page settles three tables.** For any three sizes a, b, c ≥ 3 other than 3, 3, 5
there is a plan, given by one explicit construction for all n above 100 and by listed plans
up to 100; and for 3, 3, 5 there is none. Between 101 and the unknown point where the
existence proofs begin, most cases with three tables had no known plan at all; the smallest
we found was 3, 5 and 94.

**Who did what.** OpenAI's GPT-6.3 Astra found the construction, wrote the Lean proof, the
programs in this folder and the description in [`PROOF.md`](PROOF.md), on 12 December
2026, working in the same project as the Claude sessions behind the other results in this
repository. A Claude session then treated it as it would any other candidate, except that,
since Lean checks the whole theorem, it did not review the description in words line by
line: it ran the checker itself, compared the Lean statement with the source, tested the
seating plans with a program of its own, and repeated the search for earlier work. This
page and the files in [`checkers/`](checkers/) were written with Claude.

## The statement as printed

T. Traetta, "A constructive solution to the Oberwolfach problem with a large cycle",
[arXiv:2306.12713v2](https://arxiv.org/abs/2306.12713) (Discrete Math. 347 (2024)), page 1:

> Let $K_v^*$ denote the complete graph $K_v$ if $v$ is odd, or $K_v$ minus the edges of a
> 1-factor $I$ if $v$ is even. Given any 2-regular graph $F$ of order $v$, the Oberwolfach
> problem $OP(F)$ asks for a decomposition (i.e., a partition of the edge set) of $K^*_v$
> into copies of $F$.

and, on the state of the problem:

> We notice, in particular, that no complete solution is known as soon as $F$ has 3 or
> more cycles.

In other words than the paper's: a 2-regular graph is a disjoint union of cycles; a
1-factor is a perfect matching. The same paper lists the cases known to have no solution:
F made of two triangles; four triangles; a 4-cycle and a 5-cycle; two triangles and a
5-cycle. The only one with three cycles is the last.

The case of three cycles is called the three-table Oberwolfach problem in the literature
(M. A. Ollis, "Some cyclic solutions to the three table Oberwolfach problem", Electron. J.
Combin. 12 (2005) R58). No paper we read prints it as a numbered conjecture; what is proved
here is the answer everybody expected, in full.

## What is proved

**Theorem** (`result : Claim`, checked by Lean). Let 3 ≤ a ≤ b ≤ c be integers, let
n = a + b + c, and let F be the disjoint union of cycles of lengths a, b and c. Then OP(F)
has a solution, that is, $`K_n`$ (n odd) or $`K_n`$ minus a perfect matching (n even) is
the edge-disjoint union of copies of F, **if and only if** (a, b, c) ≠ (3, 3, 5).

**What `Claim` says.** [`Statement.lean`](Statement.lean) has 51 lines and imports two
files of Mathlib about lists. The diners are the numbers 0, …, n − 1. A table is the list
of its diners in order round the table, and a night is a list of tables.

```lean
abbrev Night := List (List ℕ)
abbrev Arc := ℕ × ℕ

/-- Both directions of every step from x through the list and finally to z. -/
def path (x z : ℕ) : List ℕ → List Arc
  | [] => [(x,z), (z,x)]
  | y :: ys => (x,y) :: (y,x) :: path y z ys

def circle : List ℕ → List Arc
  | [] => []
  | x :: xs => path x x xs

def sides (t : Night) : List Arc := t.flatMap circle

def Seating (a b c : ℕ) (t : Night) : Prop :=
  t.map List.length = [a,b,c] ∧ t.flatten.Perm (List.range (a+b+c))

def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

def OP (a b c : ℕ) : Prop :=
  let n := a+b+c
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating a b c t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

def Classification : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c →
    (OP a b c ↔ ¬ (a = 3 ∧ b = 3 ∧ c = 5))

def Claim : Prop := Ober.Classification
```

- `circle` lists the pairs of neighbours round one table, each pair in both orders, the
  pair that closes the circle included. `sides` does this for all the tables of a night.
- `Seating a b c t` says that the night t has exactly three tables, of sizes a, b and c in
  this order, and that every diner sits at exactly one seat. With sizes of at least 3, that
  is one copy of F on all n vertices.
- `Matching n p` describes who misses whom. For odd n nobody misses anybody (p x = x). For
  even n the map p pairs every diner with a different diner, and that one back: a perfect
  matching.
- `OP a b c` says that there are nights and a matching such that no pair of neighbours
  occurs twice in the whole list, and two diners x ≠ y are neighbours on some night exactly
  when they are not matched. Since every pair is listed in both orders, this is a
  partition of the edges of $`K_n`$, or of $`K_n`$ minus the matching, into copies of F.
- `Claim` says, for all sizes 3 ≤ a ≤ b ≤ c: such a plan exists if and only if the sizes
  are not 3, 3, 5. Both directions are part of the theorem.

Reading choices:

- **Sorted sizes.** Any three sizes can be put in increasing order, and the tables of a
  night can be listed in that order, so nothing is lost.
- **Which matching.** The source removes "a 1-factor I". The Lean statement asks for some
  perfect matching. Any two perfect matchings of $`K_n`$ differ only by renaming the
  diners, so a plan for one gives a plan for any other.
- **The number of nights** is fixed in the statement to ⌊(n − 1)/2⌋, which is the right
  number for both parities; the other conditions imply it.
- **Three tables only.** The statement, and this result, are about exactly three tables.
  ([Another page](../oberwolfach_many/) settles four.)
- Two more definitions at the end of the file (`GoodOrder`, `InRange`) are used by the
  proof files and are not part of `Claim`.

## Idea of the proof

This outline follows GPT-6.3 Astra's description of the construction,
[`PROOF.md`](PROOF.md). That text was not reviewed line by line; the argument that is
checked is the Lean proof.

**One night, rotated.** Put m = ⌊(n − 1)/2⌋ and arrange 2m of the diners in two rows of
m, both numbered round a circle; one or two diners are left over and stay fixed. Design one
night, then shift both rows by 1, 2, …, m − 1 places to get the other nights. Two diners in
the same row at distance d stay at distance d under every shift, and likewise two diners
in different rows keep their difference. So the m nights form a valid plan as soon as the
first night uses every possible difference exactly once (with a rule for the fixed diners
and, for even n, for the pairs that are never to meet). The whole problem becomes: find one
night with three tables of the right sizes that uses every difference once. When n leaves
remainder 1 on division by 4 this is impossible for a parity reason, and the proof uses two
starting nights, each for half of the shifts, that differ by one exchange.

**Small sizes.** For n ≤ 100 the Lean files contain a starting night for each of the
23,431 triples of sizes, and Lean checks each one by computation. (Solutions in this range
were known; they are checked here again so that the theorem depends on nothing outside
Lean.)

**Two strips that can be lengthened.** For large n the starting night is built from two
long *strips*. In a strip, two paths run side by side through both rows, turn round and
come back, a little like a ladder walked up and down. A strip is made of two kinds of
pieces: straight pieces, and one turn. The key observation is that the differences used by
a strip do not depend on where its turn is, while the place of the turn decides how the
seats of the strip are divided between two tables. So each strip can be made longer by any
number of straight pieces, and the added seats can be given to the tables in any
proportion, without spoiling the count of differences. The two strips do this
independently. What remains at the ends of the strips is a bounded piece, the *end graph*,
which joins the paths into three closed tables and uses up the remaining differences. End
graphs come from a finite list found by computer search, and the proof shows how each one
is carried along as the strips grow.

**Induction.** Lengthening the strips adds 16 seats at a time (or 32), in portions of 8
per table. The Lean files hold certified starting nights for 16,483 base triples with n
between 101 and 132. Every larger triple of sizes is reached from a smaller one by adding
16 or 32 to the largest table, or 8 to each of two tables, and a short case analysis shows
that one of these steps is always available.

**The exception.** For 3, 3, 5 there are 11 diners and five nights. The first night can be
taken to be a fixed one. There are 4,680 possible second nights; explicit renamings of the
diners reduce them to eight, and for each of the eight an exhaustive search shows that the
plan cannot be completed. This non-existence was known (see [is it new?](#is-it-new)); it
is proved again inside Lean.

**How Lean proves it.** The general statements (shifting, the strips, the growth of the
end graphs, the induction) are proved as theorems. The finite data are written into the
Lean files as numbers, and Lean's kernel evaluates the checks on them: 23,431 small
triples, 56 pairs of strip pieces, 3,154 end graphs and 16,483 base triples for the
existence part, and the 4,680 second nights for the exception. No external program is
trusted, and no native code is used: the checker reports the three standard axioms only.
Section 7 of [`PROOF.md`](PROOF.md) says which Lean file holds which step.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker
([`tools/check_lean.sh`](../../tools/check_lean.sh), the same file here as in the
repository where the work was done) was run there by the reviewing session on 13 December
2026, on the Lean files that are copied here unchanged
(`tools/check_lean.sh oberwolfach_three --trusted-ref main --require-sandbox`, 48 minutes),
and printed:

```
ACCEPTED  slug=oberwolfach_three  result : Claim  (Claim as defined in conjectures/oberwolfach_three/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: d00cca6c075afc6d   proof sha256: f4f4eb35595c5b9c   files:Statement Counting Rotation Differences Marks Small Decode Ranges Initial Orders40 Orders50 Orders60 Orders70 Orders80 Orders85 Orders90 Orders95 Orders100 Finite Links Strip Geometry Seating Transport EndCheck Routes Frames Assembly Induction Families Cover TileCheck Patterns Seeds0 Seeds1 Seeds2 Seeds3 Bases101 Bases105 Bases109 Bases113 Bases117 Bases121 Bases125 Bases129 AllBases Positive Exclude Relabel Symmetry Impossibility Options Orbits Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The proof's author had obtained the same block, with the same fingerprints, the day
before. (`REVIEW.md` in the last line is the review file of the repository where the work
was done; what it found is summarised on this page.) The check is long because the
certificate data are large: 54 Lean files, about 71,000 lines, compiled once and then
replayed through Lean's kernel in a fresh process. The output says that the kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the
problem says is a judgement, made by reading [`Statement.lean`](Statement.lean) against
the source; see [what is proved](#what-is-proved), the check of the statement below, and
[how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof.
A Claude session that wrote none of the Lean files compared it with the source on
13 December 2026 and found that it says what the problem says, for both parities of n.
Besides reading it, the session wrote two tests:

- [`checkers/statement_sanity.lean.txt`](checkers/statement_sanity.lean.txt) uses the statement
  file alone. Lean accepts in it, among other things, that a table of three gives its
  three pairs of neighbours; that the matching is forced to be empty for odd n and perfect
  for even n; that the four classes of parallel lines of the affine plane of order 3 are a
  plan for 3, 3, 3 in the sense of the statement, and an explicit plan for 3, 3, 4; and
  that nights with the tables in the wrong order or a diner seated twice are refused.
- [`checkers/statement_mirror.py`](checkers/statement_mirror.py) contains a line-by-line
  copy of the Lean definitions in Python and, separately, the definition of the source
  written with sets of edges. On 1,196 correct plans both accept; on 5,980 deliberately
  damaged ones (two diners swapped, a night dropped or repeated, a diner seated twice, a
  wrong matching, two tables merged) they give the same answer every time.

The theorem has both directions, which hold the definition from two sides: if `OP` asked
too little, the case 3, 3, 5 could not be proved impossible, and if it asked too much,
plans could not exist.

**The programs.** The Python files in this folder are GPT-6.3 Astra's, unchanged.
`construct.py` prints a plan for any three sizes; `test.py` checks plans pair by pair. Run
again in the review: `test.py` passes for all 83,795 triples with n ≤ 150 and 100 random
larger ones; `verify.py` and `exception.py` repeat the finite checks of the proof outside
Lean; `lean_data.py` and `lean_frames.py` regenerate the data sections of the Lean files
and find them identical. In addition
[`checkers/independent_sweep.py`](checkers/independent_sweep.py) tests the plans printed by
`construct.py` with the edge-set definition of the review, which shares no code with
`check.py`: all 56,216 triples with 9 ≤ n ≤ 132 pass
([output](checkers/output/sweep_9_132.txt)). These programs test finitely many sizes; the
theorem for all sizes rests on the Lean proof.

To run the Lean checker, see [the front page](../../README.md#check-them-yourself); allow
about an hour for this result. To run the programs (Python 3.11 or later, standard library
only):

```bash
cd conjectures/oberwolfach_three
python3 construct.py 3 5 94          # the 50 nights for tables of 3, 5 and 94
python3 test.py --hi 100 --random 0  # every triple of sizes with n <= 100
python3 verify.py                    # strip pieces, end graphs, base triples
python3 exception.py                 # no plan for 3, 3, 5
python3 checkers/statement_mirror.py
python3 checkers/independent_sweep.py 101 116
python3 checkers/known_cases.py      # the count of cases known before
```

## Is it new?

**A plan for every three sizes: found nowhere. Much of the statement was already known, so
the grade is "partly anticipated".**

**Already known.**

- **Every sufficiently large n, without a construction.** S. Glock, F. Joos, J. Kim,
  D. Kühn and D. Osthus, "Resolution of the Oberwolfach problem", J. Eur. Math. Soc. 23
  (2021); P. Keevash and K. Staden (2022). These proofs show that a plan exists for any
  tables once n is large enough. They do not build one and give no value for "large
  enough", so they could not be joined to the computer results below.
- **Every n up to 100, by computer.** P. Adams and D. Bryant (2006, completing n ≤ 17);
  A. Deza, F. Franek, W. Hua, M. Meszka and A. Rosa (2010, n from 18 to 40); F. Salassa,
  G. Dragotto, T. Traetta, M. Buratti and F. Della Croce (2021, up to 60); M. Meszka,
  "Solutions to the Oberwolfach problem for orders up to 100", Australas. J. Combin. 89
  (2024).
- **No plan for 3, 3, 5.** Long attributed to an unpublished computer proof of
  W. Piotrowski (1979); a published proof, by integer programming, is in the paper of
  Salassa and others (2021).
- **All three sizes even** (D. Bryant and P. Danziger 2011, with R. Häggkvist 1985), and
  **all three equal** (B. Alspach, P. Schellenberg, D. Stinson and D. Wagner 1989;
  D. Hoffman and P. Schellenberg 1991).
- **Two equal tables.** A. J. W. Hilton and M. Johnson, "Some results on the Oberwolfach
  problem", J. London Math. Soc. 64 (2001): tables r, r and n − 2r for all n ≥ 12r − 1,
  and for r = 3 and 4 for all n. M. A. Ollis (2005): r ≤ 13 and n odd. By Traetta's own
  later account, his two-table paper of 2013 gives tables ℓ, ℓ and y for every y ≥ 5; we
  could not read that paper.
- **One table of three, for some n.** P. Gvozdjak, PhD thesis, Simon Fraser University
  (2004): tables 3, a and n − 3 − a for every n divisible by 4, and tables 3, 4, n − 7 and
  3, 6, n − 9 for most n.
- **One very long table.** T. Traetta (2024, the source quoted above): explicit plans when
  one table is longer than a bound that depends on the other two (at least 672 seats
  beside tables of 3 and 4). A. Burgess, P. Danziger and T. Traetta (2022): the same for
  two even or two equal tables beside a long one.
- **Special values of n**, for (almost) any tables: D. Bryant and V. Scharaschkin (2009);
  B. Alspach, D. Bryant, D. Horsley, B. Maenhaut and V. Scharaschkin (2016).
- **n = 101 and n = 103, by another AI-assisted project.** A pull request of 1 December
  2026 in the public repository `Okidoki9903/unsolved-science` (number 3629, "Prepared
  with OpenAI Codex", not merged when we looked) gives explicit plans, with a Lean check,
  for all 1,536 triples of sizes at these two orders. It states that the problem at other
  orders remains open.

**New, as far as searched.** Plans for all sizes at once. Before, by a rough count from
the results above as we read them ([`checkers/known_cases.py`](checkers/known_cases.py)),
about four fifths of all triples of sizes with n between 101 and 300 had no known plan
(543,014 of 686,039; the smallest: 3, 5, 94), and so it went on up to the unknown point
where the existence proofs take over. In particular
nothing explicit was known for two or three odd tables of different sizes, except in the
families listed. Also new, as far as we found: one explicit construction for all sizes,
and a machine-checked proof of any infinite part of the problem with three unequal tables.

**What was searched** (12 and 13 December 2026, four searches by different sessions).
zbMATH Open (titles, the phrase "Oberwolfach problem", the classes 05C51 and 05B30 for
2025 and 2026); OpenAlex (searches, and every work of 2025 and 2026 citing the papers of
Traetta, Meszka, Ollis, Glock and others, and the survey of Burgess, Danziger and
Traetta); arXiv (every paper mentioning Oberwolfach, and neighbouring searches);
MathOverflow and Mathematics Stack Exchange; Zenodo; GitHub (code, repositories, issues
and pull requests); the public collections and registries of machine-found proofs listed
in [docs/prior-art.md](../../docs/prior-art.md) and several newer ones, among them the
collection that publishes results of the same model; the statement of the whole problem in
`google-deepmind/formal-conjectures`, which is still marked open. Nothing claims the three
tables in full, and nobody was seen working on it. Traetta's paper of 2024 announces a
further paper with a better bound for one long table; we found no trace of it.

**What could not be read.** Traetta's two-table paper (J. Combin. Theory Ser. A 120
(2013)); S. Shanmuga Vadivu and A. Muthusamy, "Note on three table Oberwolfach problem"
(2016); Piotrowski's text of 1979; Ringel's and Huang, Kotzig and Rosa's original
statements; the full texts of several of the older papers above, which are cited here as
later papers describe them. Google Scholar and MathSciNet were not available. If one of
these texts holds more three-table cases than later papers say, the list of what is new
shrinks; the theorem does not change.

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from the existence part and the
  exception.
- The other 52 Lean files (GPT-6.3 Astra's, unchanged). Shifting and counting:
  `Counting`, `Rotation`, `Differences`. Small sizes: `Marks`, `Small`, `Decode`,
  `Initial`, `Ranges`, `Orders40` to `Orders100`, `Finite`. The strips: `Links`, `Strip`,
  `TileCheck`, `Patterns`. End graphs and growth: `Geometry`, `Seating`, `Transport`,
  `EndCheck`, `Routes`, `Frames`, `Assembly`, `Families`. Base triples and induction:
  `Seeds0` to `Seeds3`, `Bases101` to `Bases129`, `AllBases`, `Cover`, `Induction`,
  `Positive`. The exception: `Exclude`, `Options`, `Relabel`, `Symmetry`, `Orbits`,
  `Impossibility`.
- [`PROOF.md`](PROOF.md): the construction in words, by GPT-6.3 Astra, with a guide to the
  Lean files; not reviewed line by line.
- Programs and data (GPT-6.3 Astra's, unchanged): `construct.py` (prints a plan),
  `rotate.py`, `small.py` with `small.txt` (the starting nights for n ≤ 100), `blocks.jsonl`
  (the strip pieces), `ends.txt` (the end graphs), `check.py` and `test.py` (check plans
  pair by pair), `verify.py`, `exception.py`, `lean_data.py` and `lean_frames.py`
  (regenerate the data in the Lean files).
- [`checkers/`](checkers/): the tests written for the review, the output of the sweep, and
  `known_cases.py`, the count of the cases known before.
- `result.json`: the data behind this result's row on the front page.
