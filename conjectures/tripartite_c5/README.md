# The Mahmoodian–Mirzakhani conjecture: complete tripartite graphs split into 5-cycles whenever the three necessary conditions hold

**Proved, and machine-checked.** In 1995 Mahmoodian and Mirzakhani showed that a
complete tripartite graph can be split into 5-cycles only if the sizes of its three
parts satisfy three simple conditions, and they conjectured that the conditions are
also enough. They are. Lean accepts a theorem whose statement is the conjecture, so the
whole proof is checked by machine (11 December 2026). The proof was found by OpenAI's
GPT-6.3 Astra, then reviewed and formalised in Lean with Claude. A written proof is
kept here as the argument a person can read. The one thing Lean cannot check is that
the 38-line statement says what the paper says; it was compared with the 1995 chapter
and with five later papers that restate the conjecture.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: for positive integers r ≤ s ≤ t that are all even or all odd, with 5 dividing rs + rt + st and t ≤ 4rs/(r + s), the edges of K_{r,s,t} can be partitioned into 5-cycles |
| Source | [E. S. Mahmoodian, M. Mirzakhani, "Decomposition of complete tripartite graphs into 5-cycles", in *Combinatorics Advances* (1995), pp. 235–241](https://doi.org/10.1007/978-1-4613-3554-2_15); the conjecture is in the abstract |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the conjecture; 27 files, about 2,400 lines of proof and 12,700 lines of tables. See [machine check](#machine-check) |
| Review | The proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read it line by line on 2026-12-11 and found no hole. That session then wrote the Lean statement and directed the Lean proof. The Lean statement was compared with the sources by a session that wrote none of the Lean files |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

The complete tripartite graph $`K_{r,s,t}`$ has three sets of vertices, the *parts*, of
sizes r, s and t. Two vertices are joined by an edge exactly when they lie in different
parts. A *5-cycle* is a closed path through five different vertices. The question is
when the edges of $`K_{r,s,t}`$ can be divided among 5-cycles so that every edge is used
exactly once.

For triangles the same question is classical and the answer is rigid: the three parts
must have the same size, and then a Latin square gives the triangles. The 5-cycle is the
next odd cycle, and it allows parts of different sizes. In 1995 E. S. Mahmoodian and
M. Mirzakhani proved that three conditions on r ≤ s ≤ t are necessary:

1. r, s and t are all even or all odd;
2. 5 divides rs + rt + st, the number of edges;
3. t ≤ 4rs/(r + s), so the largest part is not too large.

They conjectured that these conditions are also sufficient, and proved it in several
cases. Over the next thirty years more cases followed: two parts
of equal size (Cavenagh and Billington, 2000), all sizes even (Cavenagh, 2002), ranges
of large odd sizes that are close together (Billington and Cavenagh, 2011; Alipour,
Mahmoodian and Mollaahmadi, 2012), and the case of equality in condition 3 (Pournader,
2026). The case of three odd, different sizes stayed open in general. Billington's
survey of 2004 lists it as Problem 2.3 and reports that the proposers offered a prize
for it.

**This page proves the conjecture.** Whenever the three conditions hold, $`K_{r,s,t}`$
splits into 5-cycles. The proof treats even and odd sizes alike and uses none of the
earlier cases.

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and
formalised in Lean with Claude. In more detail: GPT-6.3 Astra found the proof on
11 December 2026, working in the same project as the Claude sessions behind the other
results in this repository. A Claude session then treated it as it would any other
candidate: it read the proof line by line, had the tables checked again by a program
written without sight of Astra's programs, and repeated the search for earlier work.
After that it put the whole proof in Lean and wrote this page and
[`PROOF.md`](PROOF.md) from scratch. So the mathematics, including the tables in
`Data00.lean` to `Data15.lean`, is GPT-6.3 Astra's; the Lean proof, the written proof
as it stands here and this page were made with Claude.

## The statement as printed

E. S. Mahmoodian and M. Mirzakhani, "Decomposition of complete tripartite graphs into
5-cycles", in *Combinatorics Advances* (1995), pp. 235–241,
[doi:10.1007/978-1-4613-3554-2_15](https://doi.org/10.1007/978-1-4613-3554-2_15).

The necessary conditions, from the first two pages:

> **Theorem 2.1.** Let r ≤ s ≤ t. If there exists a decomposition of $`K_{r,s,t}`$ into
> 5-cycles, then the following conditions are satisfied: (i) r, s, and t all are even or
> all are odd; (ii) 5 | rs + rt + st; (iii) t ≤ 4rs/(r + s).

The conjecture, from the abstract:

> Our conjecture is that these conditions are always sufficient.

Only the first two pages of the chapter could be read (the publisher's preview). The
later page on which the conjecture is stated again could not, so here is how two later
sources print it. Alipour, Mahmoodian and Mollaahmadi (Australas. J. Combin. 54, 2012),
after restating Theorem 2.1 as their Theorem A:

> **Conjecture 1.** Three conditions given in Theorem A are also sufficient.

Billington's survey (Le Matematiche LIX, 2004), after listing the same three
conditions:

> **Problem 2.3.** Prove that the necessary conditions for a 5-cycle decomposition of
> $`K_{r,s,t}`$ are sufficient in the remaining case, when r, s, t are all odd and all
> different.

Three more papers were compared (arXiv:1907.06187, arXiv:1910.06385 and
arXiv:2608.17227). All six sources give the same three conditions and the same
conjecture.

The definitions, in other words than the papers'. $`K_{r,s,t}`$ is the graph described in
the overview. A *decomposition into 5-cycles* is a set of 5-cycles in the graph such
that every edge of the graph lies in exactly one of them. The cycles are ordinary
cycles: five different vertices, and no edge used twice.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), 38 lines, importing only Mathlib).
`Claim` says:

> for all natural numbers r, s, t with 0 < r, r ≤ s, s ≤ t, with r, s, t of the same
> parity, with 5 dividing rs + rt + st, and with t(r + s) ≤ 4rs, the graph $`K_{r,s,t}`$
> has a decomposition into 5-cycles.

This is the conjecture: the sufficiency of the three conditions. With the theorem of
1995 it gives: **for positive integers r ≤ s ≤ t, $`K_{r,s,t}`$ has a decomposition into
5-cycles if and only if the three conditions hold.** The "only if" half is Mahmoodian
and Mirzakhani's theorem. It is not part of `Claim`, and nothing is claimed for it
here; [`PROOF.md`](PROOF.md) repeats its short proof in section 1 for the reader.

The file defines, in its own words: the vertices of $`K_{r,s,t}`$ (`Fin r ⊕ Fin s ⊕ Fin t`,
that is r + s + t labelled vertices in three parts); and `HasC5Decomposition r s t`:
there are finitely many cycles, each given as five different vertices
$`c_0,\dots,c_4`$ in which $`c_i`$ and $`c_{i+1}`$ (indices modulo 5) lie in different
parts, such that every pair of vertices in different parts is a side
$`\{c_i,c_{i+1}\}`$ of exactly one of the cycles, at exactly one position i.

Reading choices:

- **Positive sizes.** Theorem 2.1 says "Let r ≤ s ≤ t" without saying that r is
  positive; a complete tripartite graph has three nonempty parts, and the 2026 paper
  (arXiv:2608.17227) writes "positive integers". `Claim` assumes 0 < r.
- **The order r ≤ s ≤ t.** As in the source. Condition (iii) depends on the order, so
  it is part of the statement. A graph whose sizes are given in another order is the
  same graph with its parts renamed.
- **Condition (iii) without division.** t ≤ 4rs/(r + s) is written t(r + s) ≤ 4rs,
  which is the same because r + s > 0. This avoids rounding in Lean's division of
  natural numbers.
- **Parity.** "All even or all odd" is written r mod 2 = s mod 2 and s mod 2 = t mod 2.
- **Decomposition.** The definition above is spelled out with labelled vertices so
  that the statement is short. [`Bridge.lean`](Bridge.lean) proves in Lean that it is
  equivalent to the form a reader of Mathlib would write: Mathlib's complete
  multipartite graph with parts of sizes r, s, t has a set of cycles of length 5
  (closed walks with Mathlib's `IsCycle`) whose edge sets are pairwise disjoint and
  cover all edges. That second form follows the definitions used for the same problem
  in `google-deepmind/formal-papers-2026` (the formalisation of arXiv:2608.17227).

## Idea of the proof

Full details are in [`PROOF.md`](PROOF.md); its sections are numbered as below.

**Three kinds of cycle (section 1).** A 5-cycle has two vertices in two of the parts
and one in the third. So there are three kinds of cycle, and counting edges between
each pair of parts shows how many of each kind a decomposition must have: numbers x, y,
z given by formulas in r, s, t. Condition (iii) says exactly that the smallest of them,
z = (4rs − t(r + s))/10, is not negative.

**From groups to vertices (section 2).** Cut the vertex set into *groups* and describe
a would-be decomposition only by the groups its cycles pass through, as a list of
"words" of five groups. Call this a *table*. The **splitting lemma** says that a table
comes from a real decomposition if (a) each pair of groups g, h in different parts is
adjacent in the words exactly $`n_gn_h`$ times, where $`n_g`$ is the size of g, and (b) at
every group g, the pairs (u, v) for which some word passes u, g, v form a bipartite
graph on the other groups. The proof replaces one group at a time by its vertices; the
choice of which vertex takes which passage is an edge colouring of a regular bipartite
multigraph, which exists by Hall's theorem. Condition (b) survives when tables are
added, as long as they share the two-colourings. So tables can be added freely: only
the total has to satisfy (a).

**Twelve groups, and a target that is linear (section 4).** Cut each part into four
groups of sizes as equal as possible. The counts required by (a) form three 4 × 4
blocks of products of group sizes. For a fixed pattern of remainders of r, s, t modulo
4 (sixteen patterns), these blocks depend linearly on a few numbers: the quotients
a, b, c of r, s, t by 4 and the counts x, y, z.

**A finite list of tables (section 5).** For each pattern there are 72 fixed tables
with common two-colourings: 64 tables $`R_{ijk}`$, one for each choice of the remainders
of a, b − a and c − b modulo 4, and eight more (M, N, L, U, V, W, P, Q) that raise a, b,
c in steps of 4 or add cycles of the three kinds in fixed amounts. These tables need
not describe decompositions of any graph themselves: in general their counts are not
products of group sizes. Only their sums matter.

**Combining (section 6).** The right $`R_{ijk}`$ plus multiples of M, N, L reaches the
right a, b, c. What is then missing is a certain number of cycles of each kind, in
units of eight: three whole numbers X, Y, Z. If they pass a simple test,

```math
Y\ge 0,\qquad 0\le Z\le Y+3,\qquad 2X\ge Y+18,
```

then a greedy choice of U, V, W, P, Q with nonnegative whole coefficients supplies
exactly the missing part. The total satisfies (a), and the splitting lemma gives the
decomposition. No table is ever subtracted.

**Large and small triples (sections 3, 5 and 7).** A short estimate shows that the
test holds for every admissible triple with r ≥ 100, except those with s = 3r, which
are the triples (r, 3r, 3r). That family and the family (r, r, 2r) are handled
directly, by the splitting lemma applied to decompositions of $`K_{1,3,3}`$ and
$`K_{2,2,4}`$ (both families were already settled in 1995). Among the 21,222 other
admissible triples with r < 100, all but 551 pass the test; each of those 551 has a
table of its own (the largest has r = 80). That makes 16 · 72 + 551 = 1703 tables.

The tables were found by a computer search. The search is not part of the proof: the
tables are written out in the Lean files, and Lean's kernel checks every property of
them that the proof uses.

## Machine check

**The whole proof is checked in Lean.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
11 December 2026 (`tools/check_lean.sh tripartite_c5 --trusted-ref main --require-sandbox`,
about eight minutes), printed:

```
ACCEPTED  slug=tripartite_c5  result : Claim  (Claim as defined in conjectures/tripartite_c5/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 904638c0a2407940   proof sha256: b58ef634c1bb8c04   files:Statement Defs SplitDefs Matching SplitCore SplitList Codes Data00 Data01 Data02 Data03 Data04 Data05 Data06 Data07 Data08 Data09 Data10 Data11 Data12 Data13 Data14 Data15 Data Small Arith Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed twice in the repository where
the work was done. (`REVIEW.md` in the last line is the review file of that repository;
what it found is summarised below.) This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. `native_decide` is not used: the
checks of the tables run inside the kernel. Whether `Claim` says what the paper says is
a judgement made by reading [`Statement.lean`](Statement.lean) against the sources; see
[what is proved](#what-is-proved) and the checks of the statement below.

**How the Lean proof is organised.** It follows `PROOF.md`:

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Defs.lean`](Defs.lean), [`SplitDefs.lean`](SplitDefs.lean) | definitions: groups, words, tables, the target blocks, the test | sections 2, 4, 6 |
| [`Matching.lean`](Matching.lean) | a bipartite multigraph in which every degree is a multiple of n has an edge colouring with n colours that is balanced at every vertex (from Hall's theorem in Mathlib) | section 2 |
| [`SplitCore.lean`](SplitCore.lean), [`SplitList.lean`](SplitList.lean) | the splitting lemma | section 2 |
| [`Codes.lean`](Codes.lean), [`Data00.lean`](Data00.lean) to [`Data15.lean`](Data15.lean), [`Data.lean`](Data.lean) | the 1703 tables, written as numbers, one file for each pattern; for each table the kernel checks that its words are legal, that it respects the two-colourings of its pattern, and that all 48 counts are as stated | section 5 |
| [`Arith.lean`](Arith.lean) | the group sizes are nonnegative and add up; if the test holds, the tables combine with nonnegative whole coefficients to the required counts; the test holds for every admissible triple with r ≥ 100 and s ≠ 3r | sections 4, 6, 7 |
| [`Small.lean`](Small.lean) | the families (r, 3r, 3r) and (r, r, 2r); and a scan, inside the kernel, of every admissible triple with r < 100: it passes the test or has a table of its own | sections 3 and 5 |
| [`Proof.lean`](Proof.lean) | the case split and `theorem result : Claim` | Conclusion |

No step of the written proof had to be corrected to make the Lean proof go through.

**Checks of the statement.** The Lean statement was written by the reviewing session.
Three things support that it says what the sources say:

1. *An independent reading.* A session that wrote none of the Lean files compared
   `Claim` clause by clause with Theorem 2.1 and the abstract of the 1995 chapter and
   with the five later sources, and looked for the usual traps (rounded division, a
   missing fifth side of the cycle, repeated cycles, an empty family of cycles). It
   found no difference. After that reading, `def Claim` was moved out of a namespace
   because the checker needs it at the top level; its text did not change.
2. *Sanity theorems* ([`StatementSanity.lean`](StatementSanity.lean), standard axioms
   only). Proved in Lean from the definition: $`K_{1,3,3}`$ has a decomposition; if
   $`K_{r,s,t}`$ has one, then 5 divides rs + rt + st and r, s, t have the same parity;
   $`K_{1,1,1}`$, $`K_{2,2,2}`$, $`K_{1,1,3}`$ and $`K_{1,1,7}`$ have none. So the definition
   accepts a true case and rejects false ones.
3. *The bridge to Mathlib's graphs* ([`Bridge.lean`](Bridge.lean), standard axioms
   only), described under [what is proved](#what-is-proved).

`StatementSanity.lean` and `Bridge.lean` are not imported by `Proof.lean`, so the
checker does not compile them; they were built separately and their axioms printed.

**Review of the proof.** Before any Lean was written, a Claude session that had no
part in finding the proof read it line by line and derived every step again by hand: the counts, the
splitting lemma (the step it tried hardest to break), the linearity, the congruences
behind X, Y, Z, the greedy choice, and the estimate for r ≥ 100. It found no error and
no gap. The tables were checked by two programs written separately, the second from a
written specification by a session that had not opened the first; the second program
also built actual lists of cycles for 606 triples and verified each as a decomposition,
edge by edge. Those programs are not in this repository. The Lean proof replaces them:
every table is in the Lean files and is checked by the kernel.

## Is it new?

**Fairly sure.** No proof of the conjecture, and no announcement of one, was found
anywhere. Every source that states a status, up to the day of the search, calls the
case of three odd, different sizes open.

**What was searched.** On 11 December 2026, from 21:05 to 21:28 UTC, by three sessions
working separately, and again the same day from 22:07 to 22:21 UTC, just before this
page was prepared, by a fourth. The second search found nothing new. Together they
covered:

- arXiv: the problem under every wording, newest first, from 2019 to the day, and the
  titles of all new papers in combinatorics from 4 to 11 December 2026; the
  versions of the three arXiv papers on the conjecture (arXiv:2608.17227 is still
  version 1, arXiv:1910.06385 version 3, arXiv:1907.06187 version 1; none has a journal
  version);
- zbMATH Open: by title, summary, author and subject class, and the works that cite
  each of the key papers; OpenAlex: by words and through the lists of works citing the
  eight key papers; Crossref;
- general theorems that might contain the result: the minimum-degree thresholds for
  decompositions into odd cycles (Hou, Hu and Wang, arXiv:2610.23471, October 2026,
  give 5/8 for 5-cycles) apply only to large triples with t at most about 1.5 r, which
  the 2012 paper already covers; other threshold and equipartite results do not apply;
- GitHub code, issues, pull requests, repositories and commits under every name of the
  problem; the public collections of machine-found proofs and the registries listed in
  [docs/prior-art.md](../../docs/prior-art.md) (among them Zenodo, the aiXiv corpus,
  Hexagon, Palomar, `isitsolved.com`, Left to Solve); `google-deepmind/formal-conjectures`
  (no statement of this conjecture) and `google-deepmind/formal-papers-2026` (it
  formalises arXiv:2608.17227 only); MathOverflow and Mathematics Stack Exchange; a
  general web search.

aiXiv's page for the problem said "Not resolved on aiXiv" on the day of the search.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The three conditions are necessary; the conjecture; the cases with two equal parts except when 5 divides r but not s; the families (2n, 2n, 4n) and (m, 3m, 3m); if (r, s, t) works then so does every multiple | Mahmoodian, Mirzakhani, *Combinatorics Advances* | 1995 |
| The same conjecture, independently, with some classes of cases (seen through its zbMATH summary only) | Liu, Du, Niu, J. Inner Mongolia Univ. | 1996 |
| Two equal parts; r and s both multiples of 10 | Cavenagh, Billington, Australas. J. Combin. 22 | 2000 |
| All sizes even | Cavenagh, Discrete Math. 256 | 2002 |
| Odd sizes with r at least 100 and t at most about 1.08 r | Billington, Cavenagh, Aequationes Math. 82 | 2011 |
| Five further triples; every admissible odd triple with r ≥ 96 and t ≤ (5/3)r − 57 | Alipour, Mahmoodian, Mollaahmadi, Australas. J. Combin. 54 | 2012 |
| All sizes multiples of 5, with t + 90 ≤ 4rs/(r + s) and t ≠ s + 10. Not refereed | Abdolmaleki, Ilchi, Mahmoodian, Shabani, arXiv:1907.06187 | 2019 |
| $`K_{9,13,19}`$, $`K_{11,13,23}`$ and constructions that mix known cases. Not refereed | Kudarzi, Mahmoodian, Naghdabadi, arXiv:1910.06385 | 2019 to 2021 |
| Every odd triple with t = 4rs/(r + s), which completes the boundary case; 117 further triples by computer. Not refereed | Pournader, arXiv:2608.17227 | August 2026 |
| Sizes of the form ab, ac, bc with a, b, c odd. A draft on GitHub, not refereed; it says that the general odd case remains open | D. Bhattacharjee, `anaxia-research/mirzakhani-open-problems` | 15 November 2026 |

The proof here uses none of these except the necessity of the conditions, which is
what makes the statement an "if and only if".

**Where the method comes from.** The splitting lemma belongs to a classical line of
ideas: A. J. W. Hilton's outline Latin squares (Math. Programming Study 13, 1980) are
exactly the case of triangles, where condition (b) holds automatically, and the
amalgamation method of Hilton, Rodger, Nash-Williams, Bahmanian and others grew from
them. The edge-colouring step is the theorem on balanced edge colourings of bipartite
multigraphs that goes back to König and de Werra. Mahmoodian and Mirzakhani's theorem
on multiples is the special case in which all groups have the same size. For 5-cycles,
with the bipartite condition, the lemma was not found in the literature. The plan of
proving existence from a fixed finite list of tables and whole-number combinations has
an analogue for Latin squares (Kemp and Lefevre, arXiv:2505.07252) and was not found
for cycle decompositions.

**Reasons for doubt.** The problem is thirty years old and had drawn new attention in
2026: a paper in August, a public draft on GitHub in November. A specialist or
another group could hold a proof that is not yet public.

**Not searched, or not readable:** arXiv papers submitted on 11 December 2026 itself,
which were not listed yet; the 1995 chapter beyond its first two pages; the
full texts of the papers of 1996, 2000, 2002 and 2011 (read through reviews and through
the later papers that restate them); Google Scholar, MathSciNet, ResearchGate and the
Internet Archive (no route from the machines used); CNKI and Iranian thesis databases.
Since papers of 2012, 2019 and 2026 by the specialists, one of the proposers among
them, call the conjecture open, an earlier proof in the older papers is not a
realistic possibility. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, assembled from the 25 helper
  files listed under [machine check](#machine-check).
- [`StatementSanity.lean`](StatementSanity.lean), [`Bridge.lean`](Bridge.lean): the
  checks of the statement. Not part of the proof.
- [`PROOF.md`](PROOF.md): the written proof the Lean proof follows, with a table
  saying where each step is in Lean.
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Some of their comments
mention `tables.jsonl`, `gen_lean_data.py` and `DataStub.lean`: the file in which
GPT-6.3 Astra stored its tables, the script that transcribed them into Lean numerals,
and a placeholder used while the Lean proof was being written. None of them is in this
repository and none is needed, because the Lean files contain the tables and Lean
checks them. The comments are not part of what Lean checks.
