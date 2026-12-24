# Short directed cycles when there is no transitive triangle

**Theorem.** Let D be an oriented graph on n vertices with no directed cycle of length at most l and no transitive triangle (x → y → z with x → z). Then some vertex has out-degree at most n/(l+1). This holds for every l, and the bound cannot be improved.

**The whole proof is checked in Lean.** This is the case k = 1 of a conjecture of Grzesik (2017), whose cases together imply the conjecture of Caccetta and Häggkvist (1978). Known before were l = 3, which is Mantel's theorem, bipartite graphs (2026), and bounds of N. Ma (2026) that come very close for l = 4 and l = 5.
The cases k ≥ 2 and the conjecture of 1978 stay open. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) (one page) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Short directed cycles when there is no transitive triangle", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/grzesik_transitive_triangle>.

| | |
|---|---|
| Kind | Partial result: the case k = 1 of the conjecture, for every l |
| Outcome | Proved for k = 1 |
| Source | [A. Grzesik, "On the Caccetta–Häggkvist conjecture with a forbidden transitive tournament", Electronic J. Combin. 24(2) (2017), P2.19](https://doi.org/10.37236/5954), Conjecture 2 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 700 lines of Lean in 7 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

An oriented graph is a set of points with one-way arcs, at most one between any two points. If many arcs leave every point, there must be a short round trip. How short? Caccetta and Häggkvist conjectured in 1978 that n points with at least n/l arcs out of
each always have a directed cycle of length at most l. This is open even for l = 3.

Grzesik proposed to reach it in steps. Step k forbids a transitive tournament on 2^k + 1 vertices (a set of points in which every two are joined, all arcs running forward in some order) and asks for a slightly stronger bound. All steps together give the conjecture of 1978.
Step 1 forbids the transitive tournament on three vertices. This page proves step 1 for every l.

The bound is sharp: put d points in each of l + 1 places around a circle and draw all arcs from each place to the next.

**What is not proved.** The steps k ≥ 2, except the case k = 2, l = 3, which Grzesik proved. Without the condition on transitive triangles nothing new is said about the conjecture of Caccetta and Häggkvist.

## The statement as printed

Grzesik (2017), Conjecture 2:

> Every oriented graph on n vertices without directed cycles of length less than or equal to l and without transitive tournament T_{2^k+1} has δ⁺ ≤ (1/(l+1) + 1/(l+1)² + 1/(l+1)³ + … + 1/(l+1)^k) n.

Here δ⁺ is the smallest out-degree. For k = 1 the bound is n/(l+1).

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every finite nonempty type V, every digraph on V and every natural number l, if the digraph is an oriented graph, has no transitive triangle and has no directed cycle of length m for 1 ≤ m ≤ l,
then some vertex x satisfies (l + 1) · outdegree(x) ≤ |V|.

Choices made in reading the source:

- An oriented graph has no loops and no two opposite arcs.
- A directed cycle of length m has m different vertices.
- "δ⁺ ≤ n/(l+1)" is written as "some vertex has out-degree at most n/(l+1)", without division.

[`Checks.lean`](Checks.lean) proves that the example with l + 1 places satisfies all the conditions and attains the bound.

## Idea of the proof

**Do not count points; follow a random walk.** Keep d arcs out of every point and let π be the long-run share of time that a random walk spends at each point. For two independent points x and y with law π, let θ be the chance that x → y is an arc. Then
θ = d · Σ π(y)², which is at least d/n. So it is enough to show (l+1)·θ ≤ 1. The numbers of arcs *into* a point, which cause the trouble in a direct count, no longer appear.

**Events that exclude each other.** Let x step to x′. The four events y → x, y → x′, x → y, x′ → y each have chance θ and exclude each other. A fifth event is: no arc x → y, and the distance from x′ to y is between 2 and l − 2. It excludes the other four
because there are no short cycles. If its chance is at least (l − 3)θ, the total is (l + 1)θ ≤ 1.

**One inequality for two steps.** To see this, let y step to y′ as well and look at the four distances from x or x′ to y or y′. There is a function of these distances that is never negative, by a check of a few cases, and whose average is the chance of the
fifth event minus (l − 3)θ. The average is easy to compute because a stationary walk looks the same before and after a step. The function was found with linear programs for small l; the pattern was then clear for all l.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh grzesik_transitive_triangle --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=grzesik_transitive_triangle  result : Claim  (Claim as defined in conjectures/grzesik_transitive_triangle/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 49f2b1a00472b954   proof sha256: 19edd03ee8343293   files:Statement Pointwise Stationary Core Main Walks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Pointwise.lean`](Pointwise.lean) | the inequality for the four distances |
| [`Stationary.lean`](Stationary.lean) | a random walk has a stationary distribution |
| [`Walks.lean`](Walks.lean) | distances, and that a short closed walk contains a short cycle |
| [`Core.lean`](Core.lean), [`Main.lean`](Main.lean) | the averages, the five events, and (l + 1)θ ≤ 1 |
| [`Proof.lean`](Proof.lean) | from θ to the number of points, small l, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the extremal example |

## Is it new?

**Fairly sure.** For l ≥ 4 nobody was found with the sharp bound for every n.

**What was searched**, on 24 December 2026, before the proof and after it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjecture and of the objects (transitive triangle, transitive tournament, directed girth, minimum out-degree);
GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| The conjecture; the case k = 2, l = 3 | A. Grzesik, [Electronic J. Combin. 24(2), P2.19](https://doi.org/10.37236/5954) | 2017 |
| The case l = 3, which is Mantel's theorem once the directions are forgotten | W. Mantel; remarked by Grzesik | 1907 |
| Bipartite digraphs, every l | [arXiv:2612.37087](https://arxiv.org/abs/2612.37087) | 2026 |
| For l = 4 less than 0.2002 n and for l = 5 less than 0.1670 n, for every n, by flag algebras. Out-degrees are whole numbers, so this already gives the sharp bound for up to 1,000 points (l = 4) and 500 points (l = 5). Also bounds for other small forbidden transitive tournaments | N. Ma, [Zenodo 24841262](https://zenodo.org/records/24841262) | 2026 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/verify.py`](code/verify.py): a test of each step on random digraphs, in exact fractions.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
