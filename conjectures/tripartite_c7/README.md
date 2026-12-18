# Complete tripartite graphs split into 7-cycles exactly when four simple conditions hold

**Settled for cycles of length 7, and machine-checked; the question for longer odd
cycles stays open.** For positive integers r ≤ s ≤ t, the edges of the complete
tripartite graph $`K_{r,s,t}`$ can be partitioned into 7-cycles if and only if
r + s + t ≥ 7, the three sizes have the same parity, 7 divides rs + rt + st, and
t(r + s) ≤ 6rs. Lean accepts a theorem whose statement is this "if and only if", so
both directions are checked by machine (12 December 2026). The proof and its Lean
formalisation were produced by OpenAI's GPT-6.3 Astra, the Lean files building on this
repository's Lean proof of the 5-cycle theorem; it was then reviewed with Claude, and the
Lean checker was re-run independently.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Partial result: the case of length 7 of a question asked for every odd length greater than 3 |
| Outcome | Proved: for positive integers r ≤ s ≤ t, $`K_{r,s,t}`$ has a decomposition into 7-cycles if and only if r + s + t ≥ 7, r, s, t have the same parity, 7 divides rs + rt + st, and t(r + s) ≤ 6rs. Lengths 9, 11, 13, … stay open |
| Source | [E. J. Billington, "Multipartite graph decomposition: cycles and closed trails", *Le Matematiche* 59 (2004), 53–72](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/162), section 2.4 |
| Machine check | **The whole proof, both directions.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the classification; 31 files, about 2,500 lines of proof and 19,400 lines of tables. See [machine check](#machine-check) |
| Review | Reviewed with Claude on 12 December 2026: the Lean statement was compared with the question, the argument was read step by step, and the Lean check was run again |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

The complete tripartite graph $`K_{r,s,t}`$ has three sets of vertices, the *parts*, of
sizes r, s and t; two vertices are joined by an edge exactly when they lie in different
parts. A *7-cycle* is a closed path through seven different vertices. The question is
for which r, s, t the edges of $`K_{r,s,t}`$ can be divided among 7-cycles so that every
edge is used exactly once.

For triangles the answer is classical: the three parts must have equal size. For
5-cycles, Mahmoodian and Mirzakhani found three necessary conditions in 1995 and
conjectured that they suffice; that conjecture is proved, with a Lean proof, on
[its own page](../tripartite_c5/) in this repository. Billington's survey of 2004 says
that for every odd length greater than 3 the problem of finding necessary and
sufficient conditions remains open.

**This page settles length 7.** Four conditions on r ≤ s ≤ t are necessary, and they
are also sufficient:

1. r + s + t ≥ 7;
2. r, s and t are all even or all odd;
3. 7 divides rs + rt + st, the number of edges;
4. t(r + s) ≤ 6rs, so the largest part is not too large.

**What is not proved.** Nothing is claimed for odd lengths 9, 11, 13 and beyond. The
question in the survey asks for all of them, and for those lengths it stays open. A
partial result for those lengths, which settles them when the parts are very large and is
partly checked in Lean (the theorem for large parts is proved on paper), is on
[a page of its own](../tripartite_odd/).

## The statement as printed

E. J. Billington, "Multipartite graph decomposition: cycles and closed trails",
*Le Matematiche* 59 (2004), no. 1–2, 53–72,
[journal page](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/162).
Section 2.4:

> When the cycle length 2k + 1 is odd and greater than 3, the problem of determining
> necessary and sufficient conditions for a decomposition of K_{r,s,t} into
> 2k + 1-cycles remains open.

The survey asks a question; it does not propose conditions. So the four conditions
above are part of what is established here, and the result is an "if and only if":
both that they are necessary and that they are sufficient.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), 48 lines, importing only Mathlib).
`Claim` says:

> for all natural numbers r, s, t with 0 < r, r ≤ s and s ≤ t, the graph
> $`K_{r,s,t}`$ has a decomposition into 7-cycles if and only if 7 ≤ r + s + t,
> r, s, t have the same parity, 7 divides rs + rt + st, and t(r + s) ≤ 6rs.

```lean
def HasC7Decomposition (r s t : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Fin 7 → V r s t),
    (∀ k, Function.Injective (c k)) ∧
    (∀ k i, part (c k i) ≠ part (c k (i + 1))) ∧
    ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin 7, s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u, v)

def Claim : Prop :=
  ∀ r s t : ℕ, 0 < r → r ≤ s → s ≤ t →
    (TripartiteC7.HasC7Decomposition r s t ↔
      7 ≤ r + s + t ∧ r % 2 = s % 2 ∧ s % 2 = t % 2 ∧
      7 ∣ r * s + r * t + s * t ∧ t * (r + s) ≤ 6 * r * s)
```

Here `V r s t` is `Fin r ⊕ Fin s ⊕ Fin t` and `part` says which of the three parts a
vertex lies in.

Reading choices:

- **The graph.** The vertices are three disjoint sets of sizes r, s and t; two
  vertices are adjacent exactly when they lie in different parts.
- **A 7-cycle** is a sequence of seven distinct vertices $`c_0,\dots,c_6`$ in which
  consecutive vertices, $`c_6`$ and $`c_0`$ included, lie in different parts. Its
  seven sides are edges of the graph.
- **A decomposition** is a finite family of such cycles in which every edge of the
  graph is a side of exactly one cycle, at exactly one position. That is a partition of
  the edge set into 7-cycles.
- **Positive sizes.** A complete tripartite graph has three nonempty parts, so
  `Claim` assumes 0 < r.
- **The order r ≤ s ≤ t.** Condition 4 depends on the order. A graph whose sizes are
  given in another order is the same graph with its parts renamed.
- **Both directions.** Since the source states no conditions, `Claim` is the full
  "if and only if"; the necessity of the four conditions is proved in Lean too.
- **The condition r + s + t ≥ 7.** Under the other three conditions it excludes only
  (r, s, t) = (1, 1, 3), which has five vertices and so no 7-cycle at all.
- **Condition 4 without division** is written t(r + s) ≤ 6rs, which avoids rounding in
  Lean's division of natural numbers.

The definition of a decomposition is the one used on the [5-cycle page](../tripartite_c5/)
with 5 replaced by 7. There it was also proved equivalent, in Lean, to the form a reader
of Mathlib would write with Mathlib's graphs and cycles; that equivalence was not redone
for length 7.

## Idea of the proof

**Necessity.** Seven distinct vertices are needed, hence r + s + t ≥ 7. Every vertex
must have even degree; a vertex of the first part has degree s + t, and so on, so the
three sizes have the same parity. The number of cycles is N = (rs + rt + st)/7, which
must be a whole number. On a cycle, the edges between the first and second parts and
those between the first and third parts together number twice the cycle's vertices in
the first part; doing the same for each part shows that the three numbers of edges a
cycle uses between the three pairs of parts have the same parity. They add up to 7, so
each is odd, and in particular each cycle uses at least one edge between the two
smaller parts. Hence N ≤ rs, which is condition 4.

From now on assume the four conditions. Then x = (st − N)/2, y = (rt − N)/2 and
z = (rs − N)/2 are whole numbers with x ≥ y ≥ z ≥ 0: they count the edges between each
pair of parts beyond the one per cycle that every cycle must use there.

**Two explicit families.** The conditions give s ≤ 5r, and s = 5r forces t = 5r. For
$`K_{r,5r,5r}`$ there is a decomposition of $`K_{1,5,5}`$ into five 7-cycles, obtained by
rotating one cycle; replacing each vertex by r copies and choosing the copies along each
cycle by a simple rule in the integers modulo r gives a decomposition of
$`K_{r,5r,5r}`$. For $`K_{r,r,3r}`$ (r ≥ 2) the third part is cut into three sets of
size r, and the cycles are written down by one formula in two indices modulo r. These
two families are set aside; the general construction below does not cover the first.

**Groups and the splitting lemma.** Cut each part into four *groups* of nearly equal
size, twelve groups in all, and describe a would-be decomposition only by the groups its
cycles pass through: a *table* is a list, with multiplicities, of cyclic words of seven
different groups, consecutive ones in different parts. The *splitting lemma* says that a
table comes from a real decomposition if (a) each pair of groups g, h in different parts
is adjacent in the words exactly $`n_g n_h`$ times, where $`n_g`$ is the size of g, and
(b) at every group g, the pairs (u, v) for which some word passes u, g, v form a
bipartite graph. The proof replaces one group at a time by its vertices; deciding which
vertex takes which passage is an edge colouring of a regular bipartite multigraph, which
exists by Hall's theorem. Condition (b) survives when tables are added, as long
as they use the same two-colourings, so tables can be added freely and only the total
has to satisfy (a). The lemma and its Lean proof are those of the 5-cycle proof, adapted
to length 7. As noted there, the idea goes back to A. J. W. Hilton's outline Latin
squares (1980) and the amalgamation method that grew from them, and the colouring step
to the balanced edge colourings of bipartite multigraphs of König and de Werra.

**Edge vectors.** Write (r, s, t) = 4(a, b, c) + e, where the pattern e lies in
{−1, 1}³ or {0, 2}³: sixteen patterns. For a fixed pattern, the 48 counts $`n_g n_h`$ that
(a) asks for depend linearly on the six numbers a, b, c, x, y, z. So it is enough to
have, for each pattern, tables whose counts move these six numbers in the right steps.

**A finite list of tables.** For each of the sixteen patterns there are 82 tables that
share one two-colouring at each group: 64 *residue tables*, one for each choice of the
remainders of a, b and c − b modulo 4, each adjusted so that what is left over later
comes in whole blocks; and 18 others, three that raise a, b and c in steps of 4 and
fifteen that add only extra edges between the pairs of parts, in blocks of eight. These tables need not
describe decompositions of any graph on their own; only their sums matter. For triples
with r < 100 that the assembly below does not reach, outside the two families, there are
1,562 *direct tables*, each with exactly the counts of its triple and the same
two-colourings as the other tables of its pattern. That makes
16 · 82 + 1,562 = 2,874 tables.

**Assembly.** For a given triple, the right residue table plus whole multiples of the
three tables that raise a, b, c reaches the right a, b, c. What is then missing is a
number X, Y, Z of extra edges for each pair of parts; by the choice of the residue
tables these are multiples of 8, their sum is a multiple of 32, and Z ≥ 0 automatically.
If X ≥ 0 and Y ≥ 0, the missing part is split into blocks of four units of eight, and
each block is exactly one of the fifteen remaining tables. No table is ever subtracted.
The total satisfies (a), and the splitting lemma gives the decomposition.

**Large and small triples.** A short estimate shows that X ≥ 0 and Y ≥ 0 hold for every
triple with r ≥ 100 that satisfies the conditions and is not in the first family. For
r < 100, every triple that fails the test (outside the two families) has a direct table.

The tables were found by a computer search, which is not part of the proof. They are
written out as data in the Lean files, and the Lean kernel checks every property of them
that the proof uses: that the words are legal, that they respect the two-colourings, and
that all 48 counts are as required.

## Machine check

**The whole theorem, both directions, is checked in Lean.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
12 December 2026 (`tools/check_lean.sh tripartite_c7 --trusted-ref main`), printed:

```
ACCEPTED  slug=tripartite_c7  result : Claim  (Claim as defined in conjectures/tripartite_c7/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5b385502556fb87b   proof sha256: aef9c78fac528de2   files:Statement Necessary Families Defs SplitDefs Matching SplitCore SplitList Codes Data00 Data01 Data02 Data03 Data04 Data05 Data06 Data07 Data08 Data09 Data10 Data11 Data12 Data13 Data14 Data15 Data Arithmetic Assembly Small Scan Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

(`REVIEW.md` in the last line is the name the checker gives to the review of the statement;
for this result, that reading is summarised under [what is proved](#what-is-proved).) This
output says that Lean's kernel accepts `result : Claim` with the three standard
axioms only. The same fingerprints were obtained in an earlier, separate run of the
checker. Whether `Claim` says what the question asks is a judgement made by reading
[`Statement.lean`](Statement.lean) against the source; see
[what is proved](#what-is-proved).

**How the Lean proof is organised.**

| File | What it proves |
|---|---|
| [`Statement.lean`](Statement.lean) | the definitions and `Claim` |
| [`Necessary.lean`](Necessary.lean) | the four conditions are necessary |
| [`Families.lean`](Families.lean) | the families $`K_{r,5r,5r}`$ and $`K_{r,r,3r}`$ |
| [`Defs.lean`](Defs.lean), [`SplitDefs.lean`](SplitDefs.lean) | groups, words, tables and the definitions for the splitting lemma |
| [`Matching.lean`](Matching.lean) | balanced edge colourings of bipartite multigraphs, from Hall's theorem in Mathlib |
| [`SplitCore.lean`](SplitCore.lean), [`SplitList.lean`](SplitList.lean) | the splitting lemma |
| [`Codes.lean`](Codes.lean), [`Data00.lean`](Data00.lean) to [`Data15.lean`](Data15.lean), [`Data.lean`](Data.lean) | the tables, one data file for each pattern, and the kernel's checks of them |
| [`Arithmetic.lean`](Arithmetic.lean), [`Assembly.lean`](Assembly.lean) | the group sizes, the linearity of the counts, the assembly, and the estimate for r ≥ 100 |
| [`Small.lean`](Small.lean), [`Scan.lean`](Scan.lean) | the scan, inside the kernel, of the triples with r < 100 |
| [`Proof.lean`](Proof.lean) | the case split and `theorem result : Claim` |

## Is it new?

**Fairly sure.** No paper, preprint, registry entry or public repository found states or
proves a classification of 7-cycle decompositions of $`K_{r,s,t}`$ with parts of
different sizes, and none states the four conditions, for length 7 or for a general odd
length, as a theorem or a conjecture. Every later source found that restates
Billington's question restates only the 5-cycle case as open. Some special cases were in
print before, and are credited below.

**What was searched.** On 12 December 2026, from 07:39 to 08:04 UTC:

- the survey itself (the full text on the journal's site), and the papers that cite it;
- zbMATH Open: by title, summary, author and subject class (05C70 and neighbours), and
  the works citing the survey, Cavenagh (1998), Cavenagh and Billington (2000),
  Mahmoodian and Mirzakhani (1995), Alipour, Mahmoodian and Mollaahmadi (2012) and
  Alspach and Gavlas (2001); OpenAlex: by words and through the lists of works citing
  sixteen related papers; Crossref;
- arXiv: the problem under several wordings, newest first, and the titles of all new
  papers in combinatorics from 2 to 11 December 2026;
- GitHub code, issues and pull requests under every name of the problem, the public
  collections of machine-found proofs and the registries listed in
  [docs/prior-art.md](../../docs/prior-art.md) (among them Zenodo, the aiXiv corpus,
  Hexagon, Palomar, `isitsolved.com`), `google-deepmind/formal-conjectures` (no
  statement of this problem), `google-deepmind/formal-papers` and
  `google-deepmind/formal-papers-2026`; MathOverflow and Mathematics Stack Exchange; the
  Internet Archive's full-text search.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| $`K_{m,m,m}`$ splits into k-cycles if and only if k divides 3m² and k ≤ 3m; for k = 7, if and only if 7 divides m | Cavenagh, Australas. J. Combin. 18 | 1998 |
| The question for odd lengths greater than 3 | Billington, *Le Matematiche* 59, section 2.4 | 2004 |
| For every odd m ≥ 5, $`K_{2m,2m,4m}`$ and $`K_{2tm,2tm,2(t+q)m}`$ (t ≥ 2, q ≤ 2) split into m-cycles; at m = 7 these are families with two equal parts and all sizes multiples of 14. Seen in the docstrings of a Lean formalisation of Alspach and Gavlas, J. Combin. Theory Ser. B 81 (2001); whether the paper states them could not be checked | `google-deepmind/formal-papers` | December 2026 |
| Minimum-degree thresholds for decompositions into odd cycles. Applied to $`K_{r,s,t}`$ they give decompositions into 7-cycles for all large enough triples in which t is below about (5/7)(r + s), with no explicit bound on "large enough" | Hou, Hu and Wang, arXiv:2610.23471; Granet, Horsley and Santrio, arXiv:2610.41266 | October 2026 |
| A decomposition of $`K_{r,s,t}`$ into 7-cycles gives one of $`K_{ar,as,at}`$ (blowing up each vertex) | standard | |

The proof here uses none of these.

A 2023 paper (Priyadarsini, Ann. Pure Appl. Math. 28) claims, read at length 7, that
$`K_{r,s,t}`$ splits into 7-cycles whenever all degrees are even, 7 divides the number of
edges and two parts are divisible by 7. That claim omits condition 4 and, read that way, is false: $`K_{1,7,7}`$ satisfies its
hypotheses, but it has 63 edges, so it would need nine cycles; every cycle of odd length
must pass through the single vertex of the small part, and nine cycles would use 18 edges
at a vertex that has only 14. It is not an earlier proof of the result here.

**Reasons for doubt.** None specific. The 5-cycle case drew new attention in 2026, and
methods like the one here could be pushed to length 7 by others; nothing of the kind had
been posted on the day of the search.

**Not searched, or not readable:** Alspach and Gavlas (2001) and other papers behind
the ScienceDirect paywall; the chapter "Cycle decompositions" by Bryant and Rodger in the
*Handbook of Combinatorial Designs* (2007) and Horsley's survey in *Surveys in
Combinatorics 2017*, which cites Billington's survey (no open copy found); Semantic
Scholar (no answer to keyword searches); Google Scholar and MathSciNet; arXiv papers
not yet listed on the day of the search. More on what
"new" means here is in [the prior-art note](../../docs/prior-art.md). If you know of
earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, assembled from the 29 helper
  files listed under [machine check](#machine-check).
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Some of their comments
mention `PROOF.md`, `tables.jsonl`, `gen_lean_data.py` and `DataStub.lean`: the written
argument the Lean proof follows, the file in which the tables were first stored, the
script that transcribed them into Lean numerals, and a placeholder used while the Lean
proof was being written. None of them is in this folder and none is needed, because the
Lean files contain the tables and Lean checks them. The comments are not part of what
Lean checks.
