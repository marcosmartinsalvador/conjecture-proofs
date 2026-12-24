# Two cycles of length k + 1 that share three to six vertices

**Theorem.** Let C and D be two cycles of length k + 1 in a graph G, with no edge in common and with at least 3 and at most 6 vertices in common. Then G has two different paths of length k with the same two end vertices. (The proof finds both inside C ∪ D.)

**The whole proof is checked in Lean**, a large case check included. It is the case of 3 to 6 common vertices of a conjecture of M. Winter (2016) that would prove Kotzig's conjecture of 1974: for k ≥ 3 no finite graph has exactly one path of length k between every two vertices. Winter proved 2 to 4 common vertices. With Bondy's theorem (not in Lean), two cycles of length k + 1 in such a graph share at least 7 vertices, as Kotzig announced in 1983; we found no published proof of that. Kotzig's conjecture stays open for k ≥ 21. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Two cycles of length k + 1 that share three to six vertices", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/winter_cycles_six>.

| | |
|---|---|
| Kind | Partial result: 3 to 6 common vertices, every k |
| Outcome | Proved for 3 ≤ s ≤ 6 |
| Source | [M. Winter, *Notes on P(k)-graphs and the conjecture of Kotzig*, Master's thesis, TU Chemnitz (January 2016)](https://www.tu-chemnitz.de/mathematik/discrete/master/martin_winter.pdf), Conjecture 3.1 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 2,750 lines of proof and about 9,400 lines of data in 36 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Partly anticipated. See [is it new?](#is-it-new) |

## Overview

Call a graph a P(k)-graph if every two of its vertices are joined by exactly one path of length k. For k = 1 these are the complete graphs, and for k = 2 the friendship theorem of Erdős, Rényi and Sós (1966) says they are the windmills: triangles sharing one vertex. In 1974 Kotzig conjectured that for k ≥ 3 there are none at all (apart from a single vertex). This is known for k ≤ 20 (Kostochka, 1988) and open for k ≥ 21.

In a P(k)-graph every edge lies on exactly one cycle of length k + 1, so these cycles cover the edges and no two of them share an edge. Bondy showed that two of them share at least 3 vertices. Winter proposed to settle the conjecture through a statement about two cycles alone: if two cycles of length k + 1 with no common edge meet in at least two vertices, their union contains two different paths of length k with the same ends. That cannot happen in a P(k)-graph, so the statement for every number of common vertices would prove Kotzig's conjecture.

This page proves Winter's statement when the two cycles have 3, 4, 5 or 6 common vertices, for every k. Together with Bondy's theorem, which is used here but not checked in Lean: in a P(k)-graph with k ≥ 3, two cycles of length k + 1 share at least 7 vertices. Kotzig announced this bound in 1983.

**What is not proved.** Seven or more common vertices, and so Kotzig's conjecture itself. The case of 2 common vertices, proved by Winter, is not part of the Lean statement.

## The statement as printed

Winter (2016), Conjecture 3.1 ("cycle-intersection-conjecture"):

> Whenever two cycles of length k + 1 intersect in at least two vertices, their union contains a double k-path.

A double k-path is a pair of different paths of length k with the same two end vertices. Winter's chapter works throughout with two cycles that have no edge in common and k ≥ 3; two cycles of length k + 1 that do share an edge already contain a double k-path (his Observation 1.2).

## What is proved

`Claim` in [`Statement.lean`](Statement.lean) says: for every type V, simple graph G on V, number k and closed walks C, D in G that are cycles of length k + 1, if no edge of C is an edge of D and the set of vertices on both has between 3 and 6 elements, then there are vertices u, v and two different walks from u to v that are paths of length k.

Choices made in reading the source:

- The two cycles have no common edge, as in Winter's setting.
- The number of common vertices is between 3 and 6. Winter's statement asks for every number from 2 up.
- The conclusion asks for the two paths in G. Winter asks for them in the union of the cycles. The weaker form is what Kotzig's conjecture needs; the proof builds them inside C ∪ D.
- k is any natural number. For k ≤ 2 no two cycles meet the hypotheses.

## Idea of the proof

**Chords.** The common vertices cut C into s arcs ("red chords") and D into s arcs ("blue chords"). What matters is the order in which D meets the common vertices and the lengths of the 2s chords: positive whole numbers, the red ones adding up to k + 1 and so do the blue ones. A red and a blue chord with the same two ends cannot both be single edges, since the graph is simple and the cycles share no edge. Every cycle of C ∪ D is a cycle of the multigraph H on the s common vertices whose edges are the chords.

**A swap.** Let Z1 and Z2 be two different cycles of H, of the same parity, |Z1| ≥ |Z2|, that share a run S of chords, and let F be the part of Z1 after one end of S up to the next vertex of Z2. Write M = (|Z1| + |Z2|)/2 and d = (|Z1| − |Z2|)/2. If k + 1 ≤ M ≤ k + |S| and (d = 0 or |F| > d), cutting both cycles inside S and moving d edges of F from one piece to the other gives two different paths of length k with the same ends ([`Swap.lean`](Swap.lean)). So a choice of (Z1, Z2, S, F) fails only if one of four linear inequalities in the chord lengths holds.

**A finite check.** Up to the symmetries of the two cycles there are 1, 2, 4 and 12 orders of D for s = 3, 4, 5, 6. Fix one, and fix the parities of the 2s lengths; then the parities of all cycle lengths are fixed. A search tree picks, at each node, a choice of (Z1, Z2, S, F) and splits into the four ways it can fail. At every leaf the linear inequalities collected on the way have no real solution, which an exact Farkas certificate (a combination with nonnegative whole-number weights that gives 0 < 0) shows. The trees have 8, 52, 386 and 7,773 parity classes and 80, 1,006, 8,519 and 548,700 leaves for s = 3, 4, 5, 6.

**In Lean.** [`Real.lean`](Real.lean) turns two cycles of a graph into the chord model and the output of the swap back into two paths of G. [`Check.lean`](Check.lean) and [`Tree.lean`](Tree.lean) define the checker of trees and certificates and prove it sound. [`Sym.lean`](Sym.lean) and [`Cover.lean`](Cover.lean) prove that relabelling preserves everything, that every order of D is a relabelling of a listed one, and that the listed parity classes cover all others up to symmetry. The trees and certificates are data, in the `W3*` to `W6*` files, checked by Lean's kernel with `decide +kernel`. The programs that found them are not trusted.

## Machine check

**The whole proof is checked in Lean.** The checker of this repository, run on 24 December 2026
(`tools/check_lean.sh winter_cycles_six --trusted-ref main --require-sandbox`, 2 hours 51 minutes), printed:

```
ACCEPTED  slug=winter_cycles_six  result : Claim  (Claim as defined in conjectures/winter_cycles_six/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 7a663f58cafbf4e5   proof sha256: 85751edd6bead697   files:Statement Swap Model Check Tree Sym Real Cover W3T W3C0 W3M W4T W4C0 W4M W5T W5C0 W5M W6T W6C0 W6C1 W6C2 W6C3 W6C4 W6C5 W6C6 W6C7 W6C8 W6C9 W6C10 W6C11 W6C12 W6C13 W6C14 W6M Sanity Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed by the checker of the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

This run is longer than the time limit of the automatic check on GitHub, so there the proof is only compiled, and the [second checker](../../docs/verification.md#a-second-checker-not-leans-own) has not been run on it.

| File | What it proves |
|---|---|
| [`Model.lean`](Model.lean) | the chord model: orders, chords, cycles of H, configurations and when they work |
| [`Swap.lean`](Swap.lean) | the swap: two paths of length k from a working configuration |
| [`Real.lean`](Real.lean) | from two cycles of a graph to the chord model and back |
| [`Check.lean`](Check.lean), [`Tree.lean`](Tree.lean) | the tree and certificate checker, and its soundness |
| [`Sym.lean`](Sym.lean), [`Cover.lean`](Cover.lean) | relabellings, and that the listed cases cover all cases |
| `W3*.lean` to `W6*.lean` | the data for s = 3, 4, 5, 6, each checked by the kernel |
| [`Sanity.lean`](Sanity.lean) | the 5-cycle and the pentagram on 5 vertices meet the hypotheses (s = 5) |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |

## Is it new?

**Partly anticipated.** Winter proved the cases of 2, 3 and 4 common vertices in 2016. Kotzig announced in 1983 that two cycles of length k + 1 in a P(k)-graph share at least 7 vertices, which covers 5 and 6 inside such graphs. We found no published proof of that, and we could not open his paper. The sources disagree: Winter writes, after his cases 2 to 4, "Indeed, Kotzig proved in [12] that these configurations also induce double k-paths" (p. 48), while Wikipedia's article on the conjecture says "Kotzig furthermore claims that any two (k+1)-cycles have at least seven vertices in common, though no proof has been published". zbMATH describes Kotzig's five pages as a summary of results, and Kostochka (1988), quoting Bondy's survey of 1985, gives only "at least three". So the statement for 5 and 6 is not new; this page gives a complete proof of 3 to 6, checked by machine.

**What was searched**, on 24 December 2026, before the proof and after it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the problem and of the objects (P(k)-graphs, generalized friendship graphs, Kotzig's conjecture, unique k-paths, cycle intersection);
GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The conjecture that P(k)-graphs do not exist for k ≥ 3 | A. Kotzig, listed by Bondy and Murty | 1974, 1976 |
| Two cycles of length k + 1 in a P(k)-graph share at least 7 vertices (stated); Winter says the cases 5 and 6 are proved there | A. Kotzig, "Regularly k-path connected graphs", Congressus Numerantium 40, 137–141 | 1983 |
| They share at least 3 vertices | J. A. Bondy, "Kotzig's conjecture on generalized friendship graphs (a survey)", Annals of Discrete Math. 27, 351–366 | 1985 |
| They share at most k − 2 vertices; no P(k)-graph for k ≤ 20 | A. V. Kostochka, "The nonexistence of certain generalized friendship graphs", Colloq. Math. Soc. János Bolyai 52 | 1988 |
| The two-cycle conjecture; the cases of 2, 3, 4, k and k + 1 common vertices | M. Winter, Master's thesis, TU Chemnitz | 2016 |
| A computer census of common-vertex counts for k = 21 only | GitHub, PlankSpank/kotzig-k21-s7 | 2026 |

**Not searched, or not readable:** Kotzig's paper of 1983 and Bondy's survey of 1985, which are not online; Liu Zhi Shan, "A result on Kotzig's conjecture", J. Inner Mongolia Univ. (1988), in Chinese; MathSciNet; a few GitHub code searches by reference numbers (rate limit). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof and its data.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
