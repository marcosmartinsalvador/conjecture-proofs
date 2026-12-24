# Six perfect matchings for cubic graphs on simple surfaces (part of the Berge–Fulkerson conjecture)

**Theorem.** Let G be a connected cubic graph without bridges, drawn on the sphere, the projective plane, the torus or the Klein bottle. Then G has six perfect
matchings that together contain every edge exactly twice. On any other closed surface, of Euler characteristic −c, the same is true for all such graphs if it is true for
all connected cubic graphs without bridges that have at most 120c vertices.

**All of it is checked in Lean.** Berge and Fulkerson conjectured in 1971 that every cubic graph without bridges has six such matchings; Albertson asked about the torus. The conjecture
itself **stays open**. Known before were the plane, the projective plane and, in effect, the torus, from the four colour theorem and two long computer proofs that extend it. The Klein
bottle, the other surfaces, and a proof that does not need the four colour theorem are new, as far as we know. The proof was found by Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Six perfect matchings for cubic graphs on simple surfaces", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/berge_fulkerson_surfaces>.

| | |
|---|---|
| Kind | Partial result: the conjecture on four surfaces, and a finite check on every other one |
| Outcome | Proved on four surfaces |
| Source | D. R. Fulkerson, "Blocking and anti-blocking pairs of polyhedra", Math. Programming 1 (1971), 168–194; for the torus, [B. Mohar's problem list](https://www.sfu.ca/~mohar/Problems/P9BergeFulkersonConjecture.html), 2001 |
| Machine check | Accepted in full by the [Lean checker](../../docs/verification.md); see [Machine check](#machine-check) |
| Review | A separate session compared the Lean statement with the source, tested the description of drawings against all embeddings of five small graphs, and ran the checker again |
| New? | Partly anticipated: three of the four surfaces follow from earlier work; see [Is it new?](#is-it-new) |

## Overview

In a *cubic* graph three edges meet at every vertex. A *perfect matching* is a set of edges that contains exactly one of the three edges at every vertex. A *bridge* is an edge whose removal cuts the
graph in two.

If the edges can be coloured with three colours so that the three edges at a vertex are different, then each colour is a perfect matching, and the three colours, each taken twice, are six matchings that contain every
edge twice. By the four colour theorem every cubic graph without bridges in the plane can be coloured like that. But some graphs cannot, the smallest being the Petersen graph. The conjecture of Berge and Fulkerson says that six matchings that contain every edge
exactly twice exist all the same. It is one of the best known open problems on matchings.

**This page proves it for the graphs that can be drawn on the sphere, the projective plane, the torus or the Klein bottle**, without crossings. For each other closed surface it brings the conjecture down to finitely many graphs: with
χ = V − E + F, the Euler characteristic, a smallest counterexample has at most 120·|χ| vertices.

Any five of the six matchings already contain every edge, so Berge's weaker conjecture, that five perfect matchings are enough to cover all edges, holds for these graphs too.

**What it does not prove:** the conjecture for all graphs. Albertson's other question on the same list, on three matchings that miss at most two edges, is not answered either. And nobody has gone through the finitely many graphs that are left for any other surface; 120 vertices are far too many for a list.

## The statement as printed

The first quotation is from [Mohar's list](https://www.sfu.ca/~mohar/Problems/P9BergeFulkersonConjecture.html); the paper of 1971 could not be opened.

> Every 2-connected cubic graph has a collection of six perfect matchings that together cover every edge exactly twice.

> Mike Albertson asked if the conjecture is easier for toroidal graphs. He can show that there are 7 matchings together containing every edge exactly twice.

## What is proved

`Claim` in [`Statement.lean`](Statement.lean) has two parts, for finite connected graphs with three edges at every vertex and no bridge:

1. If the graph is drawn in a closed surface with V − E + F ≥ 0, then it has six perfect matchings, and every edge is in exactly two of them.
2. For every whole number c ≥ 0: if all such graphs with at most 120c vertices have six such matchings, then so have all such graphs drawn in a closed surface with V − E + F ≥ −c.

Choices made in reading the source:

- **Drawn in a surface.** Lean is told a drawing by the closed walks around its faces. In a cubic graph, closed walks that never turn back and use every corner (a vertex with two of its three edges) exactly once are the same as a drawing that cuts a closed
  surface into discs: glue a disc along each walk, and the three corners at a vertex close up around it. Surfaces may be orientable or not.
- **Faces that are not discs.** If a connected graph is drawn on one of the four surfaces with other faces, then it can also be drawn with discs on one of larger Euler characteristic. So nothing is lost.
- **Parallel edges.** `Claim` is about graphs without them. The files also have the theorem with parallel edges (`BFS.main_zero` and `BFS.main_c` in `Main.lean`).
- Connected without a bridge is the same as 2-connected, for cubic graphs.

[`Sanity.lean`](Sanity.lean) tests the definitions: the Petersen graph, drawn in the projective plane with six pentagons, satisfies them, with V − E + F = 1, and the theorem gives its six matchings.

## Idea of the proof

Give every edge two of the six numbers 1 to 6, so that the three edges at a vertex use all six. That is the same as six matchings. The proof uses such labels in the way in which the four colour theorem uses colours.

**Switching.** Split the six numbers into three pairs. For a pair a, b the edges that have exactly one of them form paths and cycles, and along each of them a and b can be exchanged. For three pairs at once these exchanges do not disturb each other. This gives far more freedom than there is with
three colours.

**Excluded patches.** Take a smallest graph without the six matchings. Delete a few edges in some patch of it. What is left is smaller, so it has labels, and they are correct outside the patch. If for every way in which the paths may run outside the patch some exchange leads to labels
that extend to the patch, then the patch cannot be in a smallest graph. A computer finds nine such patches: a triangle, a 4-cycle, two pentagons with a common edge, three faces around a vertex with 5, 6, 6 or 5, 6, 7 or 6, 6, 6 edges, and three small patches that are needed for degenerate cases. How the paths run does not matter
at all, also not whether they cross. So the argument works on every surface.

**Counting.** Then at every vertex the three faces, with a, b, c edges, have 1/a + 1/b + 1/c ≤ 59/120, a little less than 1/2. The sum of these numbers over all vertices is the number of faces. So F ≤ (59/120)·V. But V − E + F ≥ −c says F ≥ V/2 − c. Together: V ≤ 120c. For c = 0 this is impossible.

The four colour theorem needs hundreds of patches because its count is much tighter. Here nine are enough.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker
([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 24 December 2026, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed (the list of files is shortened here):

```
ACCEPTED  slug=berge_fulkerson_surfaces  result : Claim  (Claim as defined in conjectures/berge_fulkerson_surfaces/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: d7265ed3eba0c0d3   proof sha256: a28d0c78e3f48165   files:Statement ... Proof (68 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 10 minutes on a computer with 4 processors and 16 GB of memory, several files at a time. It used a newer version of the checker than the one in this repository; the new one makes the same tests, but on several files at once. (`REVIEW.md` in the last line is the review file of the repository where the work was done.)

The case lists for the nine patches, 332,000 labels of the edges around a patch with 1.8 million cases, are in the files `Tab*.lean` and `Run*.lean`. A small program, defined in `Check.lean`, goes through them; it is proved in Lean that it is right (`SoundA.lean` to `SoundE.lean`), and Lean's kernel runs it (`decide +kernel`).
`native_decide`, which would trust compiled code, is not used and the checker refuses it. Whether `Claim` says what the source says is a judgement, made by reading [`Statement.lean`](Statement.lean) against it; see [how results are checked](../../docs/verification.md).

## Is it new?

**Partly anticipated.** What was known for each surface:

| Surface | Before | Here |
|---|---|---|
| Sphere (plane) | Yes, by the four colour theorem | A proof without it |
| Projective plane | Yes: Inoue, Kawarabayashi, Miyashita, Mohar and Sonobe ([arXiv:2405.16586](https://arxiv.org/abs/2405.16586), 2024) show that the graphs that cannot be coloured with three colours all come from the Petersen graph. More than 6000 patches, by computer | A proof without it |
| Torus | In effect yes: the same authors ([arXiv:2505.07002](https://arxiv.org/abs/2505.07002), 2025) show that such graphs are put together from Petersen graphs, and Máčajová and Mazzuoccolo (2020) show that a smallest counterexample is not put together along four edges. We found no paper that draws the conclusion | The first proof stated for it that we know of |
| Klein bottle | Nothing found | New |
| All others | Nothing found | A finite check |

**Work close to this, by others.**

- E. Máčajová and G. Mazzuoccolo, "Reduction of the Berge–Fulkerson conjecture to cyclically 5-edge-connected snarks", Proc. Amer. Math. Soc. 148 (2020): in a smallest counterexample no cut with four edges or fewer has a cycle on both sides.
- Hongmin Li ([Zenodo 24054912](https://zenodo.org/records/24054912), November 2026): exchanges for the labels with two of six numbers, used on cuts with five edges. The idea of exchanging along such paths is in that paper too.
- Sami Bouchebaba ([Zenodo 25584151](https://zenodo.org/records/25584151), 24 December 2026): the conjecture for graphs of carving width at most 6, by computer. That is another class of graphs.

**What was searched**, on 24 December 2026, before the work and again when it was finished: arXiv; OpenAlex, zbMATH and Zenodo; GitHub (repositories and code); and the public collections of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), among them
`hexagonmath.org` and `1337isnot1337/solved-conjectures`, whose page on this conjecture has other partial results; general web searches.

**Not readable:** Fulkerson's paper of 1971. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean): the statement, and the theorem `result : Claim`. [`Sanity.lean`](Sanity.lean): the test with the Petersen graph.
- From the statement to graphs with darts: `Simple`, `Defs`. Deleting edges and cutting: `NetBasic`, `NetDelete`, `NetContract`, `NetToCubic`, `Cuts`, `Short`, `Embed`, `Five`, `FiveFin`. Faces and the count: `Walk`, `Flags`, `Corner`, `Main`.
- The patches: `Patches`, `Pairing`, `Outer`. The program and why it is right: `Check`, `SoundA` to `SoundE`.
- For each patch (`C3`, `C4`, `W`, `Z66`, `Z67`, `P55`, `P566`, `P666`, `P567`): `Tab*` and `Run*` (data written by programs, about 26 MB in all; GitHub shows only the small ones), `Red*` (the theorem on the patch).
- [`PROOF.md`](PROOF.md): the same proof, written for people. [`programs/`](programs/): the programs that found the patches and wrote the lists. Lean checks the lists again, so they need not be trusted.
- [`result.json`](result.json): the data for the catalogue.
