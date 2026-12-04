# The Tree Product Conjecture fails for linear growth (the case d = 1)

**Disproved, on paper.** A full resolution (a disproof) of Conjecture 14 of Campbell,
Distel, Gollin, Harvey, Hendrey, Hickingbotham, Mohar and Wood. **The disproof as a
whole is not machine-checked.** It is a written proof, read line by line by two
separate sessions that did not write it (3 and 4 December 2026); neither found a hole.
The Lean checker accepts only one part: the one-dimensional core of Lemma L, the
multi-scale step. The author of the proof and both reviewers are the same AI model,
which is weaker than three independent readers.

| | |
|---|---|
| Kind | Full resolution (a disproof) |
| Outcome | Disproved: for every g and h there is a finite graph of growth at most 45r that is not a subgraph of T ⊠ K_g for any tree T of growth at most h·r |
| Source | [R. Campbell, M. Distel, J. P. Gollin, D. J. Harvey, K. Hendrey, R. Hickingbotham, B. Mohar, D. R. Wood, "Graphs of linear growth have bounded treewidth", arXiv:2210.13720v1 (25 October 2022), Electron. J. Combin. 2023, Conjecture 14](https://arxiv.org/abs/2210.13720) |
| Machine check | **Part only.** Lean 4.36.0 with Mathlib v4.36.0 accepts the one-dimensional core of Lemma L ([`Statement.lean`](Statement.lean)). The graphs, the growth bound, the passage from a tree-partition to that core, and the final counting are a written proof only. See [how it was checked](#how-it-was-checked) |
| Review | Read line by line on 2026-12-03 and on 2026-12-04 by two sessions that did not write the proof; the second wrote its reading of the proof before it opened the first's report. Neither found a hole. Same AI model as the author |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## In plain words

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

## What is proved here

**Theorem** ([`PROOF.md`](PROOF.md), section 0). For every integer g ≥ 1 and real
h ≥ 1 there is a finite graph G (planar, of treewidth 2, maximum degree 3) with
$f_G(r)\le45r$ for all r ≥ 1 that has no tree-partition of width at most g on a tree T
with $f_T(r)\le hr$ for all r ≥ 1.

**Corollary.** Conjecture 14 is false: if the functions g and h existed, the Theorem
with g(45) and max(1, h(45)) would contradict them.

Reading choices, all examined in both reviews:

- **Subgraph of T ⊠ K_g, as a tree-partition.** G is isomorphic to a subgraph of
  T ⊠ K_g exactly when there is a map from the vertices of G to the nodes of T that
  sends adjacent vertices to equal or adjacent nodes and sends at most g vertices to
  each node. This is the definition of the strong product written out. Nodes of T that
  receive no vertex still count in the growth of T.
- **The range of r.** For r = 1, 2, 3, ..., by the paper's own definition of
  $\mathbb N$. This is not a choice.
- **Finite graphs.** The counterexamples are finite and connected, so they refute the
  conjecture whether "graph" is read as finite or as possibly infinite. Later papers
  (arXiv:2607.03041, Conjecture 1; arXiv:2608.04659, Conjecture 1.1 with d = 1) state
  the conjecture for finite graphs, with h taking integer values; that changes nothing
  here. Read with disconnected infinite graphs, the 2023 wording also fails for a
  trivial reason (countably many disjoint rays; `PROOF.md`, section 7); nobody treats
  that as the conjecture, and the result here does not rely on it.
- **One constant.** The Theorem uses c = 45 only, and works for every pair (g, h),
  which is what the negation of the conjecture needs. No hypothesis is added or
  dropped.

The Lean files state something much smaller than the Theorem: see
[how it was checked](#how-it-was-checked).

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
of a statement about two integer sequences, is the part checked in Lean.**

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

## How it was checked

**There is no machine check of the disproof as a whole.** Mathlib has no
tree-partitions, no strong products with a complete graph and no growth of graphs, and
the argument is a multi-scale counting argument on an explicit family of graphs with
five nested parameters. Formalising all of it would be a large project. One part, which
is pure arithmetic on two integer sequences, is in Lean.

**What the Lean check covers.** `Statement.lean` does **not** state the disproof. Its
`Claim` is the one-dimensional core of Lemma L: natural numbers M, e, K, k, P with
e ≥ 1, K ≥ 1, $528K\le2^k$, $32k\le M$, $24kK\le M$, $32KP\le Me$; lengths
$c_0=Me$, $c_{j+1}=2c_j+2^je$, $L=c_M$; sequences $p:\mathbb N\to\mathbb Z$ and
$d:\mathbb N\to\mathbb N$ that change by at most 1 per step, with p changing only
where d = 0 at both ends of the step; the counting hypothesis of Step 1 on every
interval; and progress at most P on every atom of the dyadic layout. Then
$|p(L)-p(0)|\le2^MP+3k2^{M-1}e$. `PROOF.md`, section 8, gives the dictionary between
this statement and Lemma L, which covers Steps 2 to 4 and the string part of Step 5 of
the proof of Lemma L. The dictionary uses an integer K = gh; replacing h by its ceiling
loses nothing. The Lean proof takes a shorter route than the text (no tiles, an
induction in steps of k levels) and proves the bound with 2k in place of 3k. Both
reviews checked that `Claim` says what Lemma L needs, that its hypotheses can hold
together, and that without the counting hypothesis the conclusion is false (so that
hypothesis carries the weight, as in the written proof).

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 2026-12-04, printed:

```
ACCEPTED  slug=tree_product_linear_growth  result : Claim  (Claim as defined in conjectures/tree_product_linear_growth/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: efdb6e2a8b51917b   proof sha256: 731131f58b6bd861   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were obtained in the repository where the work was done, by the
author and in both reviews. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. It says nothing about the rest of
the proof. See [how results are checked](../../docs/verification.md).

**What is written proof only:** the graphs and Lemma 1 (the growth bound); the basic
facts (T1) to (T4) on tree-partitions; (P0) to (P3) and Step 1, that is, the passage
from a tree-partition to the two sequences; the paddings in Step 5; Lemmas 2 and 3
(the induction over generations); section 6; the reduction to an integer h; and the
dictionary between `Claim` and Lemma L.

**Two reviews.** Two sessions that wrote none of the proof read it line by line, each
trying to break it:

1. *First review, 3 December 2026.* Compared the statement with the TeX of the source,
   read the proof three times, redid every inequality and tried to defeat the Theorem
   with explicit constructions. No hole found and no correction to the proof. One
   correction to the description of the tests and ten small clarifying edits, all made.
   It then reviewed section 8 and the two Lean files, ran the checker and set the label
   to "a written proof with one part in Lean".
2. *Second review, 4 December 2026.* Wrote its reading of the statement, the proof and
   the Lean statement before opening the first review's report (it knew only that the
   first review had passed). Also compared the statement with the journal version.
   Followed the Lean route by hand as a second proof of the core inequality. No hole
   found and no correction to the proof; one more correction to the description of the
   tests (Step 1 had been tested on clusters, not on every interval), made.

**The limit of the reviews.** The author and both reviewers are the same AI model.
Three readings by one model are less than three readings by three people: a blind spot
shared by all three is possible. No mathematician outside this project has read the
proof. The Lean check is the one part that does not share that weakness.

**Tests by computer** ([`scripts/`](scripts/), with what each program tests in
[`scripts/README.md`](scripts/README.md)). Three sets of programs, written separately:
one with the proof, one during each review from the definitions alone. They test the
graphs, their growth (largest ratio seen 5.5469 exactly and 5.6019 in a sample, against
the bound 45), and the elementary facts on explicit tree-partitions of small graphs
(1,582 in the first set, about 850 of them distinct, and 331 more in the second
review), with no violation. Their limits:

- They reach the elementary layer only. The Claim of Step 3, Step 4, the conclusion of
  Lemma L, Lemmas 2 and 3 and the Theorem need $M\ge24kK$ and are not tested at all.
- Some facts are tested only in a weaker form: Step 5 only as a telescoping identity,
  the inequalities of section 6 only with the actual values of each partition, and
  (T3) by a test that never comes close to tight.
- The graphs are small (at most about 6.3 million vertices), and 13 of the 22
  instances of the first set of tree-partition tests are scaled variants of the graphs,
  not the graphs themselves.

Computations are evidence, not proof.

## Is it new?

**Fairly sure.** No proof or disproof of the case d = 1 was found, and nothing that
contains this family of graphs.

**What was searched.** On 3 December 2026, during the first review, and again on
4 December 2026 from 06:44 to 07:11 UTC, during the second review, from scratch:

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

- [`PROOF.md`](PROOF.md): the proof, the list of what it takes from the literature,
  the tests (section 7) and the dictionary with the Lean statement (section 8). Written
  proof; only the part described in section 8 is machine-checked.
- [`Statement.lean`](Statement.lean): `Claim`, the one-dimensional core of Lemma L. It
  is **not** the disproof.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`.
- [`scripts/`](scripts/): the three sets of programs and their outputs;
  [`scripts/README.md`](scripts/README.md) says what each tests and how to run it.
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Their comments refer to
`PROOF.md` and, in `Proof.lean`, to working notes (`NOTES.md`) that are not in this
repository; the comments are not part of what Lean checks.
