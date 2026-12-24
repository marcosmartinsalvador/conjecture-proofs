# Berge's strong path partition conjecture for k above half the number of vertices

**Theorem.** Let D be a finite digraph without loops, let k > |V|/2, and let P be a partition of the vertices of D into directed paths for which the sum of min(|p|, k) over the paths p is as small as possible. Then there are k disjoint stable sets such that each path p of P meets min(|p|, k) of them. For any k ≥ 1 the same holds if no directed cycle has *side arcs* into two different paths of P with at least k vertices (a side arc enters a path at a vertex that is not its first, and does not come from the vertex just before).

**The whole proof is checked in Lean.** So Berge's conjecture (1982) is true for every k above half the number of vertices; in general it stays open. For all digraphs only k ≤ 2 and k ≥ λ − 3 were known (λ is the number of vertices of a longest path). The closest earlier step is due to Lei, Shi and Yang (December 2026): one long path, with a condition on the other paths. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) (one page) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Berge's strong path partition conjecture for k above half the number of vertices", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/berge_side_arcs>.

| | |
|---|---|
| Kind | Partial result: every k > \|V\|/2, and every k when no directed cycle has side arcs into two long paths |
| Outcome | Proved in these cases |
| Source | [C. Berge, "k-optimal partitions of a directed graph", European J. Combin. 3 (1982), 97–101](https://doi.org/10.1016/S0195-6698(82)80022-X) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 1,150 lines of Lean in 8 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A digraph is a set of points joined by one-way arcs. Split the points into directed paths, and let a path with p points cost p, but never more than k. A cheap partition uses long paths. A set of points is *stable* if no arc joins two of them. A path can meet a
stable set many times, but k disjoint stable sets are hard to fit into a digraph with many arcs.

For k = 1 the theorem of Gallai and Milgram (1960) says that a partition into the fewest paths comes with one stable set that meets every path. Berge conjectured in 1982 that this holds for every k: a cheapest partition always comes with k disjoint stable sets
that meet each path as often as one can hope for. For digraphs without cycles this is known, and it contains the theorem of Greene and Kleitman on chains in ordered sets. Directed cycles are what makes the question hard.

This page proves it whenever cycles do not tie two long paths together. Call a path of the partition *long* if it has at least k points. A cycle is harmless as long as all its side arcs enter one and the same long path. So the conjecture is true when no
cycle meets two long paths, and when there is at most one long path, which is always so for k > |V|/2.

**What is not proved.** The conjecture for a partition with two or more long paths that are tied together by a cycle with side arcs into two of them.

## The statement as printed

In the words of Lei, Shi and Yang ([arXiv:2612.28170](https://arxiv.org/abs/2612.28170), Conjecture 1.5):

> For every digraph D and every positive integer s, every s-optimal path partition of D has an orthogonal partial s-colouring.

Here a path partition is s-optimal if the sum of min(|p|, s) over its paths is smallest, a partial s-colouring is a family of at most s disjoint stable sets, and it is orthogonal to the partition if every path p meets min(|p|, s) of its sets.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every finite type V, every relation `adj` on V with no loops, every k ≥ 1 and every k-optimal path partition P, if no directed cycle has side arcs into two different long paths of P, or if |V| < 2k, then there
are k pairwise disjoint stable sets C₁, …, C_k such that every path p of P meets exactly min(|p|, k) of them.

Choices made in reading the source:

- A path is a nonempty list of different vertices in which each one is joined to the next by an arc. A path partition is a finite set of paths such that every vertex lies on exactly one.
- Opposite arcs between two vertices are allowed. A cycle has different vertices, and two opposite arcs count as a cycle.
- The definitions follow the statement of the full conjecture in Google DeepMind's collection [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (pull request 11407 there). The k sets may be empty.

[`Checks.lean`](Checks.lean) tests the definitions of side arcs, of the cost and of an optimal partition on small examples.

## Idea of the proof

**Keep almost all arcs, lose all cycles.** First take a largest cycle-free set A of arcs that contains the paths of the partition and has no side arc. Then add every side arc that does not close a cycle with A. If a cycle appeared at this point, follow it from the
last point where it touches its long path to the next one. That piece lies in A, and the path itself leads back, so the arc that closed the cycle should have been left out. Here it is used that the side arcs of a cycle enter one long path only.

**Labels.** In the cycle-free digraph H obtained in this way the partition is still cheapest. A counting argument (Hall's theorem) then gives every point two whole numbers that go down along the arcs of H. Set number e takes, on every long path, the last point with a number
at least e, and the points with number e outside the long paths.

**The arcs that were left out do no harm.** If such an arc y → z had both ends in one set, A would contain a path from z back to y. Along that path the numbers stay below e, because A enters a long path only at its first point. So y has a smaller number than z, and the two are not in
the same set.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh berge_side_arcs --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=berge_side_arcs  result : Claim  (Claim as defined in conjectures/berge_side_arcs/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 0d244bf7b0d0bc10   proof sha256: af7caafa06555f60   files:Statement Dual Chains Labels Cycles Acyclic Classes Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Dual.lean`](Dual.lean) | best labels, and a matching along which they are tight (Hall's theorem) |
| [`Chains.lean`](Chains.lean) | a cycle-free matching cuts the digraph into paths |
| [`Labels.lean`](Labels.lean) | the labels are tight on an optimal partition |
| [`Cycles.lean`](Cycles.lean), [`Acyclic.lean`](Acyclic.lean) | the digraph H has no cycle |
| [`Classes.lean`](Classes.lean) | no arc joins two vertices of one set |
| [`Proof.lean`](Proof.lean) | the choice of A, each path meets enough sets, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | small tests of the definitions |

## Is it new?

**Fairly sure.** The statement was found nowhere, neither for k > |V|/2 nor with the condition on cycles.

**What was searched**, on 24 December 2026, before the proof and after it: arXiv, OpenAlex, Zenodo and Hexagon, by the names of the conjecture and of the objects (k-optimal path partition, orthogonal partial colouring, path partitions of digraphs);
GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**The closest earlier step** is in H. Lei, Y. Shi and Z. Yang, [arXiv:2612.28170](https://arxiv.org/abs/2612.28170) (17 December 2026), proof of Theorem 1.7, Case 2: for every k, the sets exist when at most one path of the partition has k or more
vertices and the vertices of each other path are pairwise adjacent. The plan is the same as here: cut the digraph down to one without cycles and read the sets off it. The choice of the arcs is different, there is no condition on the other paths, and several long paths are allowed as long as cycles do not
tie them together. K. Crick put their theorems in Lean, with the same condition ([Zenodo 25390951](https://zenodo.org/records/25390951), 18 December 2026). Lei, Shi and Yang also proved the weaker conjecture of Linial, which asks only for the number of points in the k sets.

**Other earlier work, credited here.**

| Case | Who | When |
|---|---|---|
| k = 1 | T. Gallai and A. N. Milgram | 1960 |
| No directed cycles | several proofs; see the [survey of I. B.-A. Hartman](https://doi.org/10.1016/j.disc.2005.12.039) (2006) | 1980s |
| All paths of the partition have at least k vertices | R. Aharoni and I. B.-A. Hartman, [Discrete Math. 120](https://doi.org/10.1016/0012-365X(93)90561-7) | 1993 |
| No two directed cycles share a vertex | S. Sridharan, [Discrete Math. 117](https://doi.org/10.1016/0012-365X(93)90341-P) | 1993 |
| k = 2 | E. Berger and I. B.-A. Hartman, [European J. Combin. 29](https://doi.org/10.1016/j.ejc.2006.10.003) | 2008 |
| k at least the order of a longest path minus 3 | D. Herskovics, [Discrete Appl. Math. 209](https://doi.org/10.1016/j.dam.2015.07.039) | 2015 |

In 2015 Herskovics wrote that "for general digraphs only six cases are known: k ≤ 2 and k ≥ λ − 3" (technical report 2015-13 of the Egerváry Research Group). No later paper with the case k > |V|/2 was found.

**Not searched, or not readable:** MathSciNet, and the full text of E. Berger and I. B.-A. Hartman, "A unified approach to known and unknown cases of Berge's conjecture" (2012), of Hartman's survey, and of the papers of Sridharan and co-authors (1993 to 2020), of which only abstracts were read. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/one_long_path_per_cycle.cpp`](code/one_long_path_per_cycle.cpp): a test of each step on random digraphs (compile with `g++ -O2`; arguments: seconds, seed, largest number of vertices).
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
