# Graphs with no octahedron, n²/36 edges and only small independent sets (Erdős problem 579)

**Checked in Lean. A known result:** someone else published a stronger theorem first, three
hours before this page. Erdős problem 579 asks whether a graph on n vertices with no
octahedron K_{2,2,2} and at least δn² edges must have an independent set of size at least cn,
for every δ > 0. Erdős, Hajnal, Sós and Szemerédi proved this in 1983 for δ > 1/8. In general
the answer is no. That was first proved, with a Lean proof and δ = 3/2048, by a solver named
"Jordan" on conjectures.io (accepted there on 3 October 2026). **On 20 December 2026, at 16:38
UTC, Tanmay Patil published a Lean proof for every δ < 1/16** ([the record](https://github.com/TanmayPatil-1/math-research-records/tree/b9f583c3ba90285ac3721f2c5a0bfaa626dab18d/records/erdos-579-octahedron),
made with OpenAI Codex). This page, public since 19:48 UTC the same day, has δ = 1/36: for
every ε > 0 there are arbitrarily large graphs with no octahedron, at least n²/36 edges and
no independent set of more than εn vertices. That theorem contains this one. The proof here is
correct and was found independently, but it is not a first. It was produced by OpenAI's GPT-6.3
Astra, then reviewed with Claude; the whole statement is checked in Lean, with no hypotheses.

> **Corrected on 22 December 2026.** Until then this page graded the number 1/36 "fairly sure"
> to be new. The search made on the evening of 20 December did not find Tanmay Patil's
> record, which was three hours old. See [who had what first](#is-it-new).

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check) · [who had what first](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Erdős problem 579: graphs with no octahedron and n²/36 edges", conjecture-proofs, 20 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/erdos_579_density>. Somebody else had this result first, so please cite their work before this page (see below).

| | |
|---|---|
| Kind | Known result. The problem was answered (no) by "Jordan" in October 2026, and a larger density than the one here was published by Tanmay Patil three hours before this page. The exact density stays open |
| Outcome | Proved: for every ε > 0 and every N there is a graph on some n ≥ N vertices with no octahedron, at least n²/36 edges and no independent set of more than εn vertices. The negative answer to the problem is not from here |
| Source | [Erdős problem 579](https://www.erdosproblems.com/579); P. Erdős, A. Hajnal, V. T. Sós, E. Szemerédi, "More results on Ramsey–Turán type problems", Combinatorica 3 (1983), 69–81 |
| Machine check | **The whole statement.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the sentence above, in Mathlib's own words for graphs. No hypotheses. See [machine check](#machine-check) |
| Review | By an AI session that wrote none of the files (20 December 2026): the Lean statement compared with the sentence above and with Mathlib's definitions, the checker run again, the reused files compared with the author's, the search for earlier work |
| Earlier work (not from here) | **The negative answer to the problem:** "Jordan", [conjectures.io result e4934265](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa), a Lean proof with δ = 3/2048, accepted on 3 October 2026 and rebuilt independently by three other groups. **Every density below 1/16, which contains 1/36:** Tanmay Patil, [a Lean proof](https://github.com/TanmayPatil-1/math-research-records/tree/b9f583c3ba90285ac3721f2c5a0bfaa626dab18d/records/erdos-579-octahedron) of 20 December 2026, 16:38 UTC. **The upper limit 1/8:** Erdős, Hajnal, Sós and Szemerédi (1983). See [who had what first](#is-it-new) |
| New? | No. The number 1/36 is contained in Tanmay Patil's theorem, and the negative answer is "Jordan"'s. See [who had what first](#is-it-new) |
| Who did the work | The construction and every Lean proof of it were written by OpenAI's GPT-6.3 Astra. The statement of the bound as a claim of its own ([`Statement.lean`](Statement.lean) and the last 53 lines of [`Proof.lean`](Proof.lean)), the review, the files in [`checkers/`](checkers/) and this page were made with Claude (AI models of Anthropic) |

## Overview

The *octahedron* K_{2,2,2} is the graph with six vertices in three pairs, in which two
vertices are joined exactly when they belong to different pairs. An *independent set* in
a graph is a set of vertices with no edge between any two of them.

A graph with very many edges and no large independent set must contain small dense
pieces. Ramsey–Turán theory asks how many edges are needed to force a given piece. For
the octahedron, Erdős, Hajnal, Sós and Szemerédi proved in 1983 that more than n²/8 edges
are enough: a graph on n vertices with no octahedron and at least δn² edges, δ > 1/8, has
an independent set of size at least cn, where c > 0 depends only on δ. They asked whether
the same holds for every δ > 0. This is Erdős problem 579.

The answer is no, and the first proof of that is not from here. A solver named "Jordan"
submitted a Lean proof to conjectures.io, accepted by the site's Lean check on 3 October
2026 and approved there on 6 October, that gives
graphs with no octahedron, at least (3/2048)·n² edges and independent sets smaller than
any fixed fraction of n. Three other groups have since rebuilt that proof with their own
Lean installations.

Write θ for the largest density at which such graphs exist: the supremum of the δ for
which, for every ε > 0, there are arbitrarily large graphs with no octahedron, at least
δn² edges and no independent set of more than εn vertices. The problem asked whether
θ = 0.

| | θ is | by |
|---|---|---|
| upper limit | at most 1/8 = 0.125 | Erdős, Hajnal, Sós and Szemerédi, 1983 |
| first lower bound | at least 3/2048 ≈ 0.0015 | "Jordan", Lean proof, October 2026 |
| best known here | at least 1/16 ≈ 0.063 | Tanmay Patil, Lean proof, 20 December 2026 |
| this page | at least 1/36 ≈ 0.028 | Lean proof, 20 December 2026, later the same day |

So the bound of this page was already improved when it was published. With Tanmay Patil's
bound the gap to the upper limit is a factor of 2.

**What is not proved.**

- The answer to the problem. That θ > 0 is "Jordan"'s result. The claim here implies it
  (this step is in Lean too, as `claim_gives_answer`), but it came eleven weeks later.
- The exact value of θ. It lies between 1/16 (Tanmay Patil) and 1/8.
- That 1/36 is the best this construction can do. The Lean proof fixes one choice of a
  parameter (label sets that are a third of their ground set); other choices have not
  been checked.
- Graphs for every n. The claim gives infinitely many n, not all of them, and the graphs
  are enormous.

**Who did what, and how this page came about.** GPT-6.3 Astra found the construction and
wrote its Lean proof on 20 December 2026, as an answer to the problem, which the problem's
own page still lists as open with a note that a formalisation "claims to construct a
counterexample". The review that followed the same day found what is behind that note:
"Jordan"'s proof of October. So the answer was already known, and what was left of the new
proof was its number, 1/36 (which, as became known on 22 December, was not new either). It
was inside one of its lemmas (`construct`) and not in its final statement. A Claude session stated that number as a claim of its own and proved it
from the author's lemma (about fifty lines of Lean). A second Claude session, which had
written none of the files, then compared the new statement with the sentence it should
say, ran the checker again and checked that the author's files are otherwise unchanged.
This page was written with Claude.

## The statement as printed

[Erdős problem 579](https://www.erdosproblems.com/579), as on the page on 20 December
2026 (last edited 15 December 2026):

> Let δ>0. If n is sufficiently large and G is a graph on n vertices with no K_{2,2,2}
> and at least δn² edges then G contains an independent set of size ≫_δ n.

The page adds: "A problem of Erdős, Hajnal, Sós, and Szemerédi, who could prove this is
true for δ>1/8. This formalisation claims to construct a counterexample." Its references
are the 1983 paper above and three later problem papers of Erdős. The problem has a Lean
statement in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/579.lean)
(`Erdos579.erdos_579`), which on 20 December 2026 was still marked as open there.

Here ≫_δ n means: at least cn, for a constant c > 0 that depends only on δ. A full
answer is a proof for every δ > 0, or one δ > 0 with graphs that have no octahedron, at
least δn² edges and independent sets smaller than every fixed fraction of n. The second
is what "Jordan" gave, with δ = 3/2048. This page gives it again with δ = 1/36. Since the
answer was known, it was presented at first as a partial result on the question that is
left (what is the largest such δ?); a better one was already public.

## What is proved

**Theorem.** For every ε > 0 and every N there is a graph on some n ≥ N vertices that
contains no octahedron as a subgraph, has at least n²/36 edges, and has no independent
set of more than εn vertices.

`Claim` in [`Statement.lean`](Statement.lean) is this theorem:

```lean
abbrev Oct.octahedron := completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    Oct.octahedron.Free G ∧
    (n : ℝ) ^ 2 / 36 ≤ (G.edgeFinset.card : ℝ) ∧
    (G.indepNum : ℝ) ≤ ε * n
```

How the file is read, and every choice made in reading the source:

- *The graph.* A simple graph on the vertices 0, …, n − 1 (`SimpleGraph (Fin n)`), as in
  the public Lean statement of the problem.
- *The octahedron* is Mathlib's complete multipartite graph with three parts of two
  vertices. This is the definition the public Lean statement of the problem uses.
- *No octahedron* is `octahedron.Free G`: there is no one-to-one map from the six vertices
  of the octahedron to the vertices of G that sends edges to edges. So the octahedron is
  excluded as a subgraph, not only as an induced subgraph: extra edges inside its three
  pairs do not help. This is the reading of the public Lean statement, and the stronger
  of the two for a construction.
- *At least n²/36 edges.* `G.edgeFinset.card` counts every edge once, and the division is
  a division of real numbers.
- *No independent set of more than εn vertices.* `G.indepNum` is the size of a largest
  independent set.
- *The quantifiers.* For every ε and every N there is some n ≥ N. So the graphs exist for
  infinitely many n, not for every n.

Two more statements are proved in [`Proof.lean`](Proof.lean). They are compiled with the
claim, but the checker's `ACCEPTED` is about `Claim`.

- `Oct.family`, the same thing in whole numbers, which is what the construction gives
  directly: for every h ≥ 2 there is a graph on n ≥ h vertices with no octahedron, with
  n² ≤ 36·(number of edges), and with h·(size of a largest independent set) ≤ 3n.
- `claim_gives_answer : Claim → ¬ Oct.Question`, where `Oct.Question`
  ([`Defs.lean`](Defs.lean)) is Erdős problem 579 word for word as in the public Lean
  statement. So the claim is stronger than the negative answer to the problem.

## Idea of the proof

**Two halves.** The graph has two halves of equal size. Inside each half there are few
edges: no triangle and no cycle of length four. All the density comes from the edges
between the halves, where one pair in nine is joined. With n/2 vertices in each half this
gives (n/2)²/9 = n²/36 edges.

**Where an octahedron would have to sit.** Any four vertices of an octahedron contain a
cycle of length four, so no half holds four of its six vertices: it splits three and
three. A half has no triangle, so its three vertices are one of the three pairs and one
more vertex, which is joined to both: a path with that vertex in the middle. So an
octahedron would be a path z – w – z′ in the right half, a path in the left half, and all
edges between the two paths except possibly the one between the two middle vertices. In
particular an end of the left path would see all of z, w, z′, and its neighbour, the
middle of the left path, would see z and z′.

**Labels that forbid this.** Every vertex of the right half carries a set of
*coordinates*, a third of all coordinates, and two adjacent vertices of the right half
have label sets with fewer than t coordinates in common. Every vertex of the left half
carries one coordinate i and a set X of vertices of the right half, a third of them. It
is joined to a vertex z of the right half exactly when z is in X and i is in the label
set of z. (A third times a third: this is the one in nine.) Two vertices (i, X) and (j, Y)
of the left half may be joined only if X and Y have fewer than t vertices in common and
neither i nor j is *banned*: a coordinate is banned for X ∩ Y if it lies in the label
sets of all three vertices of some path z – w – z′ of the right half with z and z′ in
X ∩ Y. An end of a left path that sees z, w and z′, next to a middle that sees z and z′,
would have a banned coordinate. So there is no octahedron.

**Why independent sets are small.** Two facts are needed, and both are proved in Lean.

- *Sets that overlap a lot are few.* Among the subsets of a ground set that have a third
  of its elements, a family in which every two members share at least t elements is a
  small fraction of all of them, small as t grows, whatever the size of the ground set.
  The Lean proof ([`Layers.lean`](Layers.lean)) is by linear algebra, in the manner of
  Ray-Chaudhuri and Wilson. This is used twice: for the label sets on the right, and for
  the sets X on the left.
- *A sparse copy of a graph.* Given a graph in which independent sets are small, replace
  every vertex by many copies and keep only few of the edges between copies, so that no
  triangle and no cycle of length four is left while independent sets stay small. The
  Lean proof ([`Plane.lean`](Plane.lean), [`Sparse.lean`](Sparse.lean)) does this with an
  explicit graph on the points of a plane over a finite field, with no random choice.

On the left one more step is needed ([`Template.lean`](Template.lean)): in a large set of
left labels, first find two sets X, Y with a small overlap that each occur with many
coordinates, and only then pick the two coordinates outside the banned ones. Because the
right half has no cycle of length four, two vertices z, z′ have at most one common
neighbour w, so few coordinates are banned and the choice is possible.

For a given h the result is a graph on n ≥ h vertices with at least n²/36 edges in which
every independent set has at most 3n/h vertices
([`Frame.lean`](Frame.lean), [`Build.lean`](Build.lean), and `construct` in
[`Proof.lean`](Proof.lean)). Taking h larger than both N and 3/ε gives the theorem.

**How this compares with the earlier proof.** The frame is the same in both: two halves
with no triangle and no cycle of length four, edges between them decided by labels, and a
rule on the labels that keeps out the two paths. The labels are different. In "Jordan"'s
proof they come from points of a cube, with tools from the analysis of Boolean functions,
and give 3/2048; its Lean file has about 18,000 lines. Here they come from sets with
small overlaps and a finite plane, and give 1/36; the nine Lean files have about 1,000
lines. The earlier file was read for this comparison, not compiled.

## Machine check

**The whole statement is checked in Lean, with no hypotheses.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
20 December 2026
(`tools/check_lean.sh erdos_579_density --trusted-ref origin/main --require-sandbox`),
printed:

```
ACCEPTED  slug=erdos_579_density  result : Claim  (Claim as defined in conjectures/erdos_579_density/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: b37334257aa5865b   proof sha256: 49b1c14786e07f38   files:Statement Defs Template Frame Build Layers Plane Sparse Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed in the repository where the work
was done, by the session that wrote the statement and by the reviewing session. The Lean
files here are copies of the files there, unchanged. (`REVIEW.md` in the last line is the
review file of that repository; what it found is summarised here.) This output says that
Lean's kernel accepts `result : Claim` with the three standard axioms only, and `Claim`
has no hypotheses: nothing is assumed beyond Lean and Mathlib. Whether `Claim` says the
theorem above is a judgement made by reading [`Statement.lean`](Statement.lean); see
[what is proved](#what-is-proved), the check of the statement below, and
[how results are checked](../../docs/verification.md).

**Where the Lean files come from.** The author's Lean proof of the negative answer has
eight files. Six of them ([`Template.lean`](Template.lean), [`Frame.lean`](Frame.lean),
[`Build.lean`](Build.lean), [`Layers.lean`](Layers.lean), [`Plane.lean`](Plane.lean),
[`Sparse.lean`](Sparse.lean)) are here with only their `import` lines changed.
[`Defs.lean`](Defs.lean) holds the definitions of the author's statement file, moved
unchanged. In [`Proof.lean`](Proof.lean) the lemmas `construct` and `small_α` are the
author's, unchanged; `family`, `result` and `claim_gives_answer` were added to state the
number as a claim. The author's own final theorem, the negative answer, was accepted by
the same checker before the review; it follows here from `claim_gives_answer`.

**Check of the statement.** `Statement.lean` was written with Claude, from the author's
lemma. A second Claude session, which wrote none of the files, compared it with the
theorem above on 20 December 2026. The file holds the imports, a comment, the octahedron
and `Claim`, and nothing else. The session read each of Mathlib's definitions that `Claim`
uses and proved in Lean, in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt), that `Claim`
is equivalent to a statement that uses nothing of a graph but which pairs of vertices are
joined (theorem `claim_iff_bare`, standard axioms only;
[`checkers/output/statement_checks.txt`](checkers/output/statement_checks.txt) says how it
was run): there are no six vertices, in three pairs, with all twelve edges between
different pairs; the number of ordered pairs of joined vertices is at least n²/18; and
every set of vertices with no edge inside has at most εn elements. It also checked that
the claim cannot hold for a trivial reason (a graph with no edges fails the count of
edges, a complete graph on six or more vertices contains an octahedron, and n ≥ N rules
out the empty graph), that `Oct.Question` is the public Lean statement of the problem
term by term, that the reused files differ from the author's only as said above, and that
the number 3/2048 of the earlier proof counts the same thing: there too it is the
coefficient of n² in a lower bound on the number of edges, for the same octahedron. The
Lean proofs themselves were not read in review; the kernel checked them.

**A program.** [`checkers/frame_check.py`](checkers/frame_check.py), written for the
review of the author's proof, tests the rule on the labels on small random examples: on
400 of them built with the rule it finds no octahedron, and with the rule switched off
it finds one in 274 of 400. It cannot test the theorem itself, whose graphs are far too
large to build. Its output is in [`checkers/output/`](checkers/output/).

**Limits.**

- What is not machine-checked is only that the Lean statement says the theorem above.
  That comparison was made by AI sessions. No mathematician has read the statement, the
  proof or this page.
- The construction was written by one AI model; the statement of this page's claim and
  its review were made with another, in two separate sessions.
- The author also wrote an account of the proof on paper. It is not published here: it
  covers more than the Lean files do, and that part has not been reviewed.

## Is it new?

**No.** Both the negative answer to the problem and a density above 1/36 were published by
others first.

**The density.** Tanmay Patil,
[`TanmayPatil-1/math-research-records`](https://github.com/TanmayPatil-1/math-research-records/tree/b9f583c3ba90285ac3721f2c5a0bfaa626dab18d/records/erdos-579-octahedron), folder `records/erdos-579-octahedron`, commit
b9f583c of 20 December 2026, 16:38 UTC: for every d < 1/16, every c > 0 and every N there is a
graph on n ≥ N vertices with no octahedron, at least dn² edges and no independent set of cn
vertices or more. The Lean file was made with OpenAI Codex under Tanmay Patil's direction; it was
announced a minute later as
[issue 84 of plasma-ai/erdos](https://github.com/plasma-ai/erdos/issues/84). An hour later a
second record followed that reaches 1/16 itself. The Lean file was read for this page, not
compiled. The Lean proof here was finished at 18:06 UTC and this page became public at 19:48
UTC, so the other proof came first; the two were found independently. This became known here on 22
December 2026, and the result was moved to the known results.

**What was already there before December.**

- *The negative answer.* A Lean proof by a solver named "Jordan", submitted to
  conjectures.io
  ([result e4934265](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa)),
  accepted by the site's Lean check on 3 October 2026 and approved there on 6 October,
  with δ = 3/2048. It has been rebuilt independently three times: by
  [plasma-ai/erdos](https://github.com/plasma-ai/erdos) (13 October 2026), by the
  grandchallenge project (19 November 2026) and by isitsolved.com (29 November 2026,
  [claim IIS-C-2196](https://isitsolved.com/claims/2196) and journal entry
  iis:2611.00439). The conjectures.io site did not answer on 20 December 2026, so its
  record was read through these three; the Lean file was read in the copy that
  isitsolved.com publishes with its rebuild. On that day the problem's own page, the
  public database of the problems' statuses (`teorth/erdosproblems`) and
  formal-conjectures still listed the problem as open, which is how a second proof came
  to be written.
- *The upper limit 1/8* is the theorem of Erdős, Hajnal, Sós and Szemerédi (1983).
- Before October 2026 no construction with a positive density was found anywhere: the
  question was restated as open, for example by Balogh and Lenz
  ([arXiv:1109.4428](https://arxiv.org/abs/1109.4428)) and by Liu, Reiher, Sharifzadeh and
  Staden ([arXiv:2103.10423](https://arxiv.org/abs/2103.10423)).

**What was searched for the number before this page was released** (20 December 2026,
evening): any density above
3/2048, any remark that the constant of the first construction can be raised, any claimed
exact value, and any upper limit below 1/8.

- The first proof's own Lean file, and the pages of its three rebuilds. Each gives
  3/2048 and nothing more. The wiki page of plasma-ai/erdos on the problem (updated
  4 December 2026) puts the density in the range from 3/2048 to 1/8 and no closer; the
  grandchallenge editorial on the problem says the same, that neither bound is the sharp
  value, and names improving them as what is left to do.
- [erdosproblems.com/579](https://www.erdosproblems.com/579) (no comments and no proof
  claims), the problem database `teorth/erdosproblems`, formal-conjectures (no statement
  about a density), and the public task files of conjectures.io on GitHub.
- Public collections of AI-found proofs and their registries:
  `1337isnot1337/solved-conjectures` (both branches, issues and pull requests),
  `vincentkoc/solved-conjectures`, `lefttosolve2/open-math-agents`,
  `KenWuqianghao/kenwu-lab`, the Palomar registry, isitsolved.com.
- GitHub code search (sixteen queries, about twenty files opened), arXiv from 1 October
  to 20 December 2026, OpenAlex, zbMATH Open, Zenodo, MathOverflow and Mathematics Stack
  Exchange.

Nothing was found that evening that gives a density above 3/2048, an exact value, or an
upper limit below 1/8. The search missed Tanmay Patil's record, then three hours old: it read
the files of plasma-ai/erdos, not its issues. The only recent texts on the problem besides the records above are three notes
on Zenodo (1 and 3 December 2026) that prove the statement under extra conditions and say
the problem itself is open.

**Not searched, or could not be opened:** conjectures.io itself and the web archives; the
comments of one issue of the grandchallenge project; Google Scholar and MathSciNet; X and
Discord; anything not yet public. The full texts of Simonovits and Sós (2001), Sudakov
(2003) and Rödl (1985), and the abstract of Hu and Lin (2025), could not be opened in the
search for the problem itself. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

| File | What it is |
|---|---|
| [`Statement.lean`](Statement.lean) | The octahedron and `Claim` |
| [`Proof.lean`](Proof.lean) | The author's `construct` (the graph, for a given h) and `small_α`; then `family`, `theorem result : Claim` and `claim_gives_answer` |
| [`Defs.lean`](Defs.lean) | The definitions the proof uses, and Erdős problem 579 as `Oct.Question` |
| [`Layers.lean`](Layers.lean) | Sets that overlap a lot are few |
| [`Plane.lean`](Plane.lean), [`Sparse.lean`](Sparse.lean) | The graph on a finite plane, and the sparse copy of a graph |
| [`Template.lean`](Template.lean) | The banned coordinates are few; independent sets of left labels are small |
| [`Frame.lean`](Frame.lean), [`Build.lean`](Build.lean) | Two halves and the edges between them: no octahedron, the count of edges, independent sets |
| [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) | The review's Lean theorems about what `Claim` means. Not part of the proof; kept as text because the checker reads only the Lean files of the folder itself |
| [`checkers/frame_check.py`](checkers/frame_check.py) | The review's program for the rule on the labels |
| [`checkers/output/`](checkers/output/) | Saved output of the program and of the Lean test file, as run on 20 December 2026 |
| `result.json` | The data behind this result's entry in the catalogue |

The program needs Python 3 and its standard library only.
