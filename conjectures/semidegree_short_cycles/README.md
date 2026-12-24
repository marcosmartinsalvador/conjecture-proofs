# Minimum in- and out-degree n/4 forces a directed cycle of length at most 4

**Theorem.** Let D be a digraph on n vertices in which at least n/4 arcs enter and at least n/4 arcs leave every vertex. Then D has a directed cycle of length at most 4. The number n/4 cannot be lowered.

**The whole proof is checked in Lean.** For all degrees equal this is the case of girth 5 of a conjecture of Behzad, Chartrand and Wall (1970): an r-regular digraph without directed cycles of length at most 4 has at least 4r + 1 vertices.
It is a partial result on the conjecture of Caccetta and Häggkvist (1978), which asks the same with out-degrees only, and for every length. Both stay open. Length 3 follows from the proof of Seymour's second neighbourhood conjecture by OpenAI (2026).
The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) (two pages) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Minimum in- and out-degree n/4 forces a directed cycle of length at most 4", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/semidegree_short_cycles>.

| | |
|---|---|
| Kind | Partial result: length 4, with a condition on in-degrees as well as out-degrees |
| Outcome | Proved for length 4 |
| Source | [B. D. Sullivan, "A summary of problems and results related to the Caccetta–Häggkvist conjecture", arXiv:math/0605646](https://arxiv.org/abs/math/0605646), Conjectures 2.1, 4.1 and 6.1 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above and the neighbourhood theorem below; about 1,400 lines of Lean in 9 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A digraph is a set of points with one-way arcs. If many arcs leave every point, there must be a short round trip. How short? Caccetta and Häggkvist conjectured in 1978 that n points with at least n/l arcs out of each always have a directed cycle of length at most l.
Behzad, Chartrand and Wall had asked it in 1970 for digraphs in which the same number of arcs enters and leaves every point. Even that was open for every l ≥ 4, and for l = 3 it was settled only in 2026.

This page settles l = 4 when both the in-degrees and the out-degrees are at least n/4. The bound is sharp: put 4r + 1 points on a ring and draw arcs from each point to the next r points.

Behind it is a theorem on neighbourhoods. Write B(v) for the number of other vertices that can be reached from v in at most j + 1 steps.

**Neighbourhood theorem.** Let j ≥ 1. If a digraph has no directed cycle of length at most 2j, then some vertex v has B(v) ≥ (j + 1) · outdegree(v).

For j = 1 this is Seymour's second neighbourhood conjecture. For j = 2 it gives the theorem on n/4: the ball of radius 3 around v has at least 3r other points, and it cannot contain any of the r points with an arc to v.

**What is not proved.** Nothing new is said about digraphs where only the out-degrees are large, and for longer cycles the neighbourhood theorem gives less than the conjecture of 1970: no directed cycle of length at most 2j gives n ≥ (j + 2)r + 1 for j ≥ 2, and the conjecture asks for 2jr + 1.

## The statement as printed

Sullivan (2006), Conjecture 4.1 (Behzad, Chartrand, Wall):

> The minimum number of vertices in an r-regular digraph G with girth g is r(g − 1) + 1.

and Conjecture 2.1 (Caccetta, Häggkvist):

> Every simple n-vertex digraph with minimum out-degree at least r has a cycle with length at most ⌈n/r⌉.

A digraph is r-regular if every in-degree and every out-degree is r; the girth is the length of a shortest directed cycle.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) has two parts.

1. `SemidegreeQuarter`: for every finite nonempty type V, every digraph on V and every r ≥ 1, if |V| ≤ 4r and every vertex has at least r out-neighbours and at least r in-neighbours, there is a directed cycle of length k for some k with 1 ≤ k ≤ 4.
2. `Neighbourhoods`: the neighbourhood theorem, for every j ≥ 1.

Choices made in reading the source:

- A directed cycle of length k has k different vertices. Loops and pairs of opposite arcs are allowed and count as cycles of length 1 and 2. For the digraphs of the source, which have none, nothing changes.
- The first part is the statement for girth 5 with "at least r" in place of "exactly r", so it contains the regular case.
- [`Checks.lean`](Checks.lean) proves that 4r cannot be replaced by 4r + 1, for every r.

## Idea of the proof

The proof extends the short proof of Seymour's conjecture by Bourneuf, Charbit, Coulomb and Thomassé (2026), which is the case j = 1.

**From one vertex to all sets.** In a smallest counterexample every set X of vertices, not empty and not everything, expands too slowly. Write X₁, X₂, ... for the sets reached from X in at most 1, 2, ... steps. Then |X_{j+1}| − |X₁| < j(|X₁| − |X|). This extends lemmas of Seacrest and of OpenAI.

**A potential that always falls.** Let f(X) = |X₁| + |X₂| + ... + |X_j| − j|X|. By the inequality, one step always lowers it: f(X₁) < f(X). For j = 1 this is the quantity used before; the point of the proof is that this particular sum does the same work for every j.

**All vertices at once.** Give every vertex v a set H_v that contains the ball of radius j around v, so that no two different vertices lie in each other's sets. This is possible because there are no cycles of length at most 2j. Choose the sets with the least total potential.
For each t = 1, ..., j shrink every set to the points that all vertices t steps before v agree on, and then let it grow by t steps. The result is again an allowed family. The main lemma says that the shrinking, averaged over t, does not raise the total potential. The growing lowers it. So one of the j new families
has a smaller total than the least one, a contradiction.

**The main lemma** is a count of pairs when every two vertices are comparable. The general case follows by adding comparable pairs step by step, with Hall's theorem.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh semidegree_short_cycles --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=semidegree_short_cycles  result : Claim  (Claim as defined in conjectures/semidegree_short_cycles/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 4f1e681a939f0a93   proof sha256: 337789ebe3fdb258   files:Statement Basic Tournament Main Reduction Final Cycle Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Basic.lean`](Basic.lean) | sets reached in s steps, and the potential |
| [`Reduction.lean`](Reduction.lean) | from one vertex to all sets |
| [`Tournament.lean`](Tournament.lean) | the main lemma when every two vertices are comparable |
| [`Main.lean`](Main.lean) | the main lemma in general |
| [`Final.lean`](Final.lean) | the neighbourhood theorem |
| [`Cycle.lean`](Cycle.lean), [`Proof.lean`](Proof.lean) | walks, cycles and degrees, and `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | the extremal example |

## Is it new?

**Fairly sure.** Nobody was found with the sharp bound for length 4, with regular digraphs or with both degrees at least n/4. A preprint of 17 November 2026 ([arXiv:2611.22909](https://arxiv.org/abs/2611.22909)) says that the version with both degrees is open except for length 3.

**What was searched**, on 24 December 2026, on the day of the proof: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjectures and of the objects (directed girth, semidegree, regular digraph, second and third neighbourhood);
GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| Seymour's second neighbourhood conjecture, the case j = 1; it gives length 3 when both degrees are at least n/3 | [OpenAI](https://github.com/openai/math) | 2026 |
| A short proof of it, which the proof here extends | R. Bourneuf, P. Charbit, S. Coulomb and S. Thomassé, [arXiv:2611.32872](https://arxiv.org/abs/2611.32872) | 2026 |
| The step from one vertex to sets of vertices, for j = 1 | T. Seacrest, [arXiv:1808.06293](https://arxiv.org/abs/1808.06293), then OpenAI | 2018, 2026 |
| An inequality for two relations. It gives, without cycles of length at most 3, a vertex with at least as many vertices at distance 3 as at distance 1 | J. Chang, Y. Feng and Y. Zhao, [arXiv:2612.38920](https://arxiv.org/abs/2612.38920) | 2026 |
| Out-degrees at least 0.2825 n force a cycle of length at most 4 | Correia, [Zenodo 25260464](https://zenodo.org/records/25260464) | 2026 |

A theorem for the whole ball around v is what the rainbow conjecture of Seymour and Sullivan (Conjecture 6.1 in Sullivan's list) asks when all colours are equal; there it is enough that no cycle has length at most j + 1, and that stays open for j ≥ 2.
Burckel's version with single distances (Conjecture 6.13 there) is false: A. Ferudun, [Zenodo 23445795](https://zenodo.org/records/23445795).

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/check_main_lemma.cpp`](code/check_main_lemma.cpp): a test of the neighbourhood theorem, the main lemma and the new families on random digraphs with up to 13 vertices (about five million, no failure).
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
