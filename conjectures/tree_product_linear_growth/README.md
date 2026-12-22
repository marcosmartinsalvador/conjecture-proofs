# The Tree Product Conjecture fails for linear growth (the case d = 1)

**Theorem.** For every g and h there is a finite connected graph, with at most 45r vertices in
every ball of radius r, that is not a subgraph of T ⊠ K_g for any tree T with at most h·r
vertices in every ball of radius r. So Conjecture 14 of Campbell, Distel, Gollin, Harvey,
Hendrey, Hickingbotham, Mohar and Wood (2022) is false.

**The whole disproof is checked in Lean** (since 4 December 2026). The
[written proof](PROOF.md) is the argument a person can read. Both were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 5 December 2026: [doi:10.5281/zenodo.24858301](https://doi.org/10.5281/zenodo.24858301). This page is the current version.

| | |
|---|---|
| Kind | Full resolution (a disproof) |
| Outcome | Disproved: for every g and h there is a finite connected graph of growth at most 45r that is not a subgraph of T ⊠ K_g for any tree T of growth at most h·r |
| Source | [R. Campbell, M. Distel, J. P. Gollin, D. J. Harvey, K. Hendrey, R. Hickingbotham, B. Mohar, D. R. Wood, "Graphs of linear growth have bounded treewidth", arXiv:2210.13720v1 (25 October 2022), Electron. J. Combin. 2023, Conjecture 14](https://arxiv.org/abs/2210.13720) |
| Machine check | **The whole disproof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) contains "Conjecture 14 is false"; about 2,900 lines of Lean in 14 files. See [machine check](#machine-check) |
| Review | The written proof was read line by line on 2026-12-03 and on 2026-12-04 by two sessions that did not write it; neither found a hole. The Lean statement was compared with the paper's TeX on 2026-12-04 by a third session that wrote none of the Lean files |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

The *growth* of a graph measures how many vertices fit within distance r of a vertex.
A graph has linear growth if every ball of radius r has at most c·r vertices. Paths and
cycles have linear growth; a grid does not.

Campbell and seven coauthors proved in 2022 that graphs of linear growth have bounded
treewidth, and more: each of them sits inside a "blown-up tree", a tree T in which every
node is replaced by a small clique K_g, with g depending only on c. They conjectured
that the tree T can be chosen to have linear growth itself (Conjecture 14). This is the
case d = 1 of a more general conjecture for growth c·r^d, the Tree Product Conjecture.

The cases d ≥ 2 were disproved in 2026 by others (Illingworth, Norin and Steiner for
d = 4; Munaro for every d ≥ 2), and the last of those papers names d = 1 as the only
open case.

**This page shows that the case d = 1 is false too.** There is one fixed constant, 45,
and for every g and h a finite graph whose balls of radius r hold at most 45r vertices,
which does not fit inside any blown-up tree T ⊠ K_g whose tree has balls of at most h·r
nodes. The graphs are explicit: a long path with a parallel path added across each
interval of a nested family of intervals, the intervals placed in a dyadic pattern.
They are planar, have treewidth 2 and maximum degree 3.

With the earlier disproofs for d ≥ 2, which are other people's, the Tree Product
Conjecture fails for every d.

## The statement as printed

R. Campbell, M. Distel, J. P. Gollin, D. J. Harvey, K. Hendrey, R. Hickingbotham,
B. Mohar, D. R. Wood, "Graphs of linear growth have bounded treewidth",
arXiv:2210.13720v1 (25 October 2022, the only arXiv version); Electron. J. Combin.
30(3) (2023), #P3.1, with the same wording.

> **Conjecture 14.** There exist functions $g \colon \mathbb R \to \mathbb N$ and
> $h \colon \mathbb R \to \mathbb R$ such that for any $c \geq 1$, every graph $G$ with
> growth $f_G(r)\leq cr$ is isomorphic to a subgraph of $T\boxtimes K_{g(c)}$ for some
> tree $T$ with growth $f_T(r)\leq h(c)r$.

The number 14 is counted from the TeX source: theorems and conjectures share one
counter there.

The definitions, in other words than the paper's. The growth $f_G(r)$ of a graph is the
largest number of vertices of a subgraph of radius at most r; for a finite graph this is
the largest ball of radius r. The paper defines $\mathbb N$ as the set of positive
integers and the growth on $\mathbb N$, so the bounds on growth are statements for
r = 1, 2, 3, .... The strong product $T\boxtimes K_g$ replaces every node of T by a
clique of g vertices and every edge of T by all edges between the two cliques.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), 70 lines, importing only Mathlib).
`Claim` has two parts:

1. for every natural number g and real number h there is a finite connected graph G
   with $f_G(r)\le45r$ for every integer r ≥ 1 that is not isomorphic to a subgraph of
   T ⊠ K_g for any tree T with $f_T(r)\le hr$ for every integer r ≥ 1;
2. `¬ Conjecture14`, where `Conjecture14` is the conjecture as printed, for finite
   graphs: there are functions $g\colon\mathbb R\to\mathbb N$ and
   $h\colon\mathbb R\to\mathbb R$ such that for every real c ≥ 1 every finite graph
   with $f_G(r)\le cr$ is isomorphic to a subgraph of $T\boxtimes K_{g(c)}$ for some
   tree T with $f_T(r)\le h(c)r$.

The file defines, in its own words: the ball of radius r (vertices joined to v by a
walk of length at most r); "growth at most c·r" (every ball of radius r ≥ 1 is finite
and has at most c·r vertices); the strong product (distinct pairs, each coordinate equal
or adjacent); "isomorphic to a subgraph" (an injective map of the vertices that sends
edges to edges); and "a subgraph of T ⊠ K_g for a tree T of growth at most h·r", with
K_g the complete graph on g vertices and T a tree in Mathlib's sense (connected and
acyclic) on any vertex type.

**On paper** ([`PROOF.md`](PROOF.md), section 0), the same statement with more about
the graphs: they are planar, have treewidth 2 and maximum degree 3. **Those three
properties are in the written proof only; the Lean statement does not mention them.**

Reading choices, examined in the reviews:

- **Finite graphs.** The paper assumes from its Section 2 on that every graph is finite
  ("For the remainder of the paper, we assume that every graph is finite"), and
  Conjecture 14 comes after that sentence, so the finite statement is the paper's own.
  Later papers (arXiv:2607.03041, Conjecture 1; arXiv:2608.04659, Conjecture 1.1 with
  d = 1) also state it for finite graphs. Nothing is claimed here for infinite graphs.
- **Growth through balls.** The paper defines $f_G(r)$ as the largest number of
  vertices of a subgraph of radius at most r. Such a subgraph lies in a ball of radius
  r, and a ball induces such a subgraph, so the two give the same number; the review
  proved this in Lean as a sanity check.
- **The range of r.** For r = 1, 2, 3, ..., by the paper's own definition of
  $\mathbb N$ as the positive integers. This is not a choice.
- **Subgraph of T ⊠ K_g.** As in the paper: a subgraph, not an induced subgraph. Nodes
  of T that receive no vertex still count in the growth of T. Lean allows the tree to
  live on any type, finite or infinite; that only makes `Conjecture14` easier to
  satisfy, so its negation says more.
- **Natural numbers.** Lean's ℕ contains 0 and the paper's does not; again this only
  gives `Conjecture14` more room.
- **One constant.** Part 1 uses c = 45 for every pair (g, h), which is more than the
  negation of the conjecture needs.

## Idea of the proof

**The graphs** (`PROOF.md`, section 1). Fix integers n ≥ 1 and M ≥ 2, and put
N = 2^M. An *atom* of generation 0 is a path of M edges. An atom of generation γ + 1 is
a path made of: a stretch of padding; N atoms of generation γ in a row, where the gap
between the i-th and the (i+1)-th has length proportional to $2^{v(i)}$ ($v$ is the
2-adic valuation) but is only a fraction 1/M of an atom at its smallest; and padding
again. Take one atom P of generation n. For every atom A inside P (all generations),
add a new path, the *rung* of A, of the same length as A, joining its two ends. The
result $G_{n,M}$ is planar, series-parallel and of maximum degree 3.

**Lemma 1: growth at most 45r** (section 2). Distances between vertices of the base
path are the same as along the path, and in any window of the base path the atoms of
size at least r have only a few ends (at most 6 in a window of length 2r), while the
smaller atoms have total length at most three times the window. So a ball of radius r
holds at most 21r vertices around a base vertex and 45r around any vertex.

**Tree-partitions** (sections 3 and 4). Suppose G has a tree-partition of width g on a
tree T of growth at most h·r, and put K = gh. Then every set of vertices that maps into
a ball of radius m of T has at most Km vertices. For an atom A, let $P_A$ be the path of
T between the images of its two ends. The rung of A is mapped onto a walk that covers
$P_A$, and rungs are disjoint, so **every node of T lies on $P_A$ for at most g atoms
A**.

**Lemma L, the multi-scale step.** Project the base path of an atom onto a path π of T
along $P_A$. Suppose each sub-atom makes little progress along π. The counting bound
says that the base path cannot stay close to π for long; so each cluster of sub-atoms
hangs off π in a few long excursions that swallow its smaller clusters, gaps included,
and only a fraction of about k/M of the gap length (k is about $\log_2 K$) can advance
along π. Hence the atom itself makes little progress along π. **This step, in the form
of a statement about two integer sequences, was the first part checked in Lean**
(3 December 2026; now `Core.lean`).

**Induction over generations** (section 5). Applying Lemma L generation by generation:
an atom whose image path $P_A$ is long needs sub-atoms whose paths run along it, and
those need sub-atoms of their own, and so on; each generation puts one more rung on a
common node. Since a node lies on at most g paths, an atom of generation g or more has
its two ends close together in T: $\ell(B)\le|B|/(32K)$.

**The end** (section 6). In the atom of generation g + 1, take a run of $2^u\ge8K$
consecutive sub-atoms of generation g, each of length s. Each has its two ends close
together in T, and the gaps between them are short. So all of the more than $2^us$
vertices of the run map into a ball of T that, by the growth of T, can hold less than a
third of them. This is a contradiction. The parameters are $M=64gk\lceil K\rceil$ and
n = g + 1.

Two remarks. With gaps as long as the atoms, the atoms could be pinched and the
argument would say nothing; that is why the gaps are short. With one generation only
(n = 1), folding each cycle onto the base path gives a tree-partition of width 3 on a
path; in general folding gives width n + 2 on a path, so the number of generations has
to grow with g (the Theorem takes n = g + 1).

## Machine check

**The whole disproof is checked in Lean.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
4 December 2026 (`tools/check_lean.sh tree_product_linear_growth --trusted-ref main`), printed:

```
ACCEPTED  slug=tree_product_linear_growth  result : Claim  (Claim as defined in conjectures/tree_product_linear_growth/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 64859305c8c0be2c   proof sha256: a1c77ede79bb8766   files:Statement Core Family FamilySum FamilyEnds Ladder TreeMetric LadderBall LadderGrowth Partition PartitionCount PartitionChain Induction Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were obtained in the repository where the work was done, by the
author and by the session that reviewed the statement. This output says that Lean's
kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the paper says is a judgement made by reading [`Statement.lean`](Statement.lean)
against the paper; see [what is proved](#what-is-proved) and the reviews below.

**How the Lean proof is organised.** It follows `PROOF.md`:

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Ladder.lean`](Ladder.lean) | the graph built from a finite family of intervals (a base path with a parallel path over each interval); it is connected | section 1 |
| [`Family.lean`](Family.lean) | the nested family of atoms, as intervals | section 1 |
| [`FamilySum.lean`](FamilySum.lean), [`FamilyEnds.lean`](FamilyEnds.lean) | the two counting facts about the family behind the growth bound | section 2 |
| [`LadderBall.lean`](LadderBall.lean), [`LadderGrowth.lean`](LadderGrowth.lean) | every ball of radius r has at most 45r vertices (Lemma 1) | section 2 |
| [`TreeMetric.lean`](TreeMetric.lean) | paths in a tree, handled through distances | sections 3 and 4 |
| [`Partition.lean`](Partition.lean), [`PartitionCount.lean`](PartitionCount.lean), [`PartitionChain.lean`](PartitionChain.lean) | what a tree-partition of bounded width on a tree of bounded growth gives along the base path | section 3; Step 1 of Lemma L |
| [`Core.lean`](Core.lean) | the one-dimensional core of Lemma L (the part checked first, on 3 December 2026, unchanged except that its statement is now called `CoreClaim` and its proof `core`) | section 4, Steps 2 to 5 |
| [`Induction.lean`](Induction.lean) | Lemma L for an atom, the induction over generations (Lemmas 2 and 3) and the final count | sections 4 to 6 |
| [`Proof.lean`](Proof.lean) | the assembly: `theorem result : Claim` | section 6 |

The Lean proof differs from the text in presentation only: a path in the tree is never
an object (positions along it and distances to it are computed from distances between
nodes), and Lemmas 2 and 3 become one induction over chains of nested atoms. No gap
was found in the written proof while formalising it.

**Reviews.** Three sessions that did not write what they read:

1. *First review of the written proof, 3 December 2026.* Compared the statement with
   the TeX of the source, read the proof three times, redid every inequality and tried
   to defeat the Theorem with explicit constructions. No hole found and no correction
   to the proof. One correction to the description of the tests and ten small
   clarifying edits, all made. It then reviewed section 8 of `PROOF.md` and the first
   Lean files (now `Core.lean`) and ran the checker.
2. *Second review of the written proof, 4 December 2026.* Wrote its reading of the
   statement and the proof before opening the first review's report. Also compared the
   statement with the journal version and followed the Lean route of the core by hand.
   No hole found and no correction to the proof; one more correction to the
   description of the tests, made.
3. *Review of the Lean statement, 4 December 2026.* Compared the 70 lines of
   `Statement.lean` with the paper's TeX, fetched again, definition by definition (the
   choices are listed under [what is proved](#what-is-proved)); checked that `Claim` is
   not true for a silly reason (for example that "is a subgraph of T ⊠ K_g for a tree
   of linear growth" can hold at all); proved eight small sanity lemmas about the
   definitions in Lean; and ran the checker again. It did not read the Lean proofs:
   the kernel checked them.

**Tests by computer**, made before the full Lean proof existed ([`scripts/`](scripts/),
with what each program tests in [`scripts/README.md`](scripts/README.md)). Three sets of
programs, written separately: one with the proof, one during each review of the written
proof. They test the graphs, their growth (largest ratio seen 5.5469 exactly and 5.6019
in a sample, against the bound 45), and the elementary facts on explicit tree-partitions
of small graphs, with no violation. They reach only the elementary steps; the whole
argument is covered by the Lean proof.

## Is it new?

**Fairly sure.** No proof or disproof of the case d = 1 was found, and nothing that
contains this family of graphs.

**What was searched.** On 3 December 2026, during the first review, and again on
4 December 2026 from 06:44 to 07:11 UTC, during the second review, from scratch (a
short repeat at 19:27 UTC and a fuller one from 20:01 to 20:20 UTC the same day, before
this page was updated to the full Lean proof, found nothing new):

- arXiv: phrase and author queries (19 on 3 December, 36 on 4 December), the listings of
  math.CO and cs.DM from July to December 2026, and of math.MG and math.GR for the last
  weeks; the source has one version, and so do the two 2026 papers below;
- every work that cites the source (OpenAlex and Semantic Scholar: nine), the one that
  cites arXiv:2607.03041, and none that cite arXiv:2608.04659; zbMATH, Crossref and
  OpenAlex phrase searches;
- problem lists: the Barbados 2024 workshop list still says the conjecture is "open
  even in the linear growth case (d = 1)" (Problem 34 in the copy of 16 March 2024,
  Problem 39 in that of 22 March 2024); the 2025 and 2026 lists do not mention growth;
- GitHub code, issues and pull requests by the three arXiv numbers and by phrases; the
  public collections of machine-found proofs and the registries listed in
  [docs/prior-art.md](../../docs/prior-art.md) (among them Zenodo, the aiXiv corpus,
  Hexagon, Palomar, `isitsolved.com`, Left to Solve, `google-deepmind/formal-conjectures`);
  MathOverflow and Mathematics Stack Exchange.

Registries that mark "the Tree Product Conjecture" as disproved mean the general
conjecture, on the strength of the two 2026 papers; aiXiv's own entry says "which
leaves only d = 1 open". One paper appeared between the two searches,
arXiv:2612.04784, "Iterated Treewidth" (3 December 2026); it has nothing on growth.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The conjecture, and the theorem that graphs of linear growth are subgraphs of T ⊠ K_g for some tree T (with no control of the growth of T) | Campbell, Distel, Gollin, Harvey, Hendrey, Hickingbotham, Mohar, Wood, arXiv:2210.13720 | 2022 |
| The general conjecture is false for d = 4 | Illingworth, Norin, Steiner, arXiv:2607.03041 | July 2026 |
| The general conjecture is false for every d ≥ 2; "d = 1 the only open case" | Munaro, arXiv:2608.04659 | August 2026 |
| The case d = 1 holds for chordal graphs, cactus graphs, graphs whose blocks are chordal or cycles, and graphs of bounded cyclomatic number; an equivalent form by chordal supergraphs. AI-made by its own account, not refereed | `graph-theory-AI/Graph-Theory-LLM-Proofs`, `attacks/2210.13720__00` | 1 September 2026 |
| The case d = 1 holds when every block has bounded cycle rank. Not refereed | Yicen Ma, Zenodo, DOI [10.5281/zenodo.24725574](https://doi.org/10.5281/zenodo.24725574) | 1 December 2026 |
| An unfinished attempt at a proof by the original authors; it proves no case with control of the growth of the tree | `patmorin/grid-minors-products`, `backups/old.tex` | last change January 2024 |

The two partial results for d = 1 are positive and cover classes that do not contain
the graphs here: $G_{n,M}$ is a single block with unboundedly many independent long
cycles, and is not chordal. Nothing found contradicts the Theorem: the published
theorems on tree-partitions bound the degree, the order or the pathwidth of the tree,
never its growth.

**Reasons for doubt.** The conjecture has been known since 2022 and was taken up by
strong groups in 2026; a specialist could hold a counterexample that is not yet public.
Several groups work through open conjectures with AI and post what they find within
days.

**Not searched:** Google Scholar (no route from the machines used); the keyword search
of Semantic Scholar (refused every query; its citation lists worked); zbMATH's list of
citing works; MathSciNet; anything that exists only in an unmerged branch on GitHub,
since code search sees default branches only. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the definitions, `Conjecture14` and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, assembled from the twelve
  helper files listed under [machine check](#machine-check) (`Core.lean`, `Family.lean`,
  `FamilySum.lean`, `FamilyEnds.lean`, `Ladder.lean`, `LadderBall.lean`,
  `LadderGrowth.lean`, `TreeMetric.lean`, `Partition.lean`, `PartitionCount.lean`,
  `PartitionChain.lean`, `Induction.lean`).
- [`PROOF.md`](PROOF.md): the written proof the Lean proof follows, the list of what it
  takes from the literature, the tests (section 7) and the dictionary between the
  first Lean check and Lemma L (section 8).
- [`scripts/`](scripts/): three sets of programs and their outputs, made before the
  full Lean proof; [`scripts/README.md`](scripts/README.md) says what each tests and
  how to run it.
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Their comments refer to
`PROOF.md` and sometimes to working notes that are not in this repository; the comments
are not part of what Lean checks.
