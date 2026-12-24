# Every graph of maximum degree d has a straight-line drawing with all angles at least c·log d / d² (a question of 1990)

**Theorem.** There is a constant c > 0 such that every finite graph of maximum degree at most d can be drawn in the plane with straight edges so that any two edges at a common
vertex form an angle of at least c·log d / d².

**The whole proof is checked in Lean.** Formann, Hagerup, Haralambides, Kaufmann, Leighton, Symvonis, Welzl and Woeginger proved the bound c/d² in 1990, and showed that some graphs allow no
more than C·log d / d². So the theorem gives the right order, and closes the gap between the two bounds. The proof takes two pages. It was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Every graph of maximum degree d has a straight-line drawing with all angles at least c·log d / d²", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/angular_resolution>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: angle c·log d / d² for every graph of maximum degree d; with the upper bound of 1990 this is the right order |
| Source | M. Formann, T. Hagerup, J. Haralambides, M. Kaufmann, F. T. Leighton, A. Symvonis, E. Welzl and G. Woeginger, "Drawing graphs in the plane with high resolution", FOCS 1990 and [SIAM J. Comput. 22 (1993), 1035–1052](https://doi.org/10.1137/0222063); [open problem 6 of chapter 55, "Graph drawing"](https://www.csun.edu/~ctoth/Handbook/chap55.pdf), by E. Di Giacomo, G. Liotta and R. Tamassia, in the Handbook of Discrete and Computational Geometry, 3rd edition, 2017 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 3,500 lines of Lean in 16 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source asks |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Draw a network with straight lines. If two lines leave the same point in almost the same direction, they are hard to tell apart. So one wants all the angles between lines at a common point to be large. The smallest of
these angles is called the *angular resolution* of the drawing. Lines may cross each other.

If a point has d lines, some angle there is at most 2π/d. But the points also get in each other's way. Suppose that all points stand on one circle. Then the angle between the lines from v to u and from v to w depends
only on u and w, and not on v. So any two points with a common neighbour need places that are well apart, there can be about d² such points around each one, and the angle is about 1/d². That is the bound of 1990, and it holds for every graph. In the other
direction, the same paper showed that some graphs allow no angle larger than C·log d / d².

Which of the two is right? The Handbook of Discrete and Computational Geometry lists this as an open problem. **This page shows that the larger one is right: log d / d² can always be reached.**

## The statement as printed

From the abstract of the paper of 1993, where R is the best angle that a drawing of the graph can have, and d is the maximum degree:

> […] Ω(1/d²) ≤ R ≤ 2π/d for any graph. […] by using a counting argument that R = O(log d/d²) for many graphs.

E. Di Giacomo, G. Liotta and R. Tamassia, chapter 55 of the Handbook (preliminary version of 10 August 2017), open problem 6:

> Close the gap between the Ω(1/d²) universal lower bound and the O(log d/d²) existential upper bound on the angular resolution of straight-line drawings of general graphs (Table 55.2.3).

Table 55.2.3 gives the paper of Formann and others for both bounds. Here "universal" means for every graph, and "existential" means for some graphs.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a real number c > 0 such that, for every natural number d and every finite graph G in which each vertex has at most d neighbours, there is a map p from the vertices to the plane with these properties: different vertices go to different
> points; no three of the points are on a line; and for every vertex v and any two different neighbours u and w of v, the angle at p(v) between p(u) and p(w) is at least c·log d / d².

The edges are the straight segments between the points. As no three points are on a line, no edge passes through another vertex. The constant c does not depend on the graph or on d.

**Not in Lean:** the upper bound of 1990. It is quoted from the paper's abstract and the Handbook, and [`PROOF.md`](PROOF.md), section 5, gives a short reason for it.

The constant c of the proof is about 10^(−206), and no attempt was made to improve it. So this is a result about growth with d: for any network that one can really draw, the bound of 1990 is the larger one. For drawings *without crossings* (open problem 7 on the same list) nothing new is shown.

[`Checks.lean`](Checks.lean) proves four small facts that would fail if the definitions were wrong: the two axes form an angle of π/2 at the origin; the bound c/d² of 1990 follows; the new bound is larger than any constant times 1/d² when d is large;
and a path with two edges does get a positive angle.

## Idea of the proof

**A strip instead of a circle.** Put all points very close to a parabola, in a thin strip along it. If the points were exactly on the parabola, the difference between the slopes of the lines ca and cb would not depend on c, just as the angle does not on the circle. In the strip it depends on c a little, and this is what gives the logarithm.

**A coarse place and a fine place.** Each point gets a coarse place, one of about d⁴ cells of the strip, and then a fine place inside its cell. Take two edges ca and cb. In most cases the coarse places already
make the angles of the triangle a, b, c large enough. If not, call the triple *active*. Then a and b are close to each other, c is far from both, and whether the angle is large enough depends, up to a tiny error, only on the fine places of
**a and b**. The fine place of c does not matter.

**Avoiding the bad patterns.** Choose the coarse places at random. Because the angle does depend a little on c, it is very unlikely that the same pair a, b is active with two different points c, or that three active pairs close up to a triangle. By the Lovász
local lemma all such patterns can be avoided at the same time. The same lemma also keeps the number of active pairs at each point small.

**A colouring.** Join a and b if they are in an active triple. This graph has no triangles. Now the fine places are the "colours", and each edge forbids some pairs of colours. For graphs without triangles there is a well-known gain of a logarithm over the
obvious way of colouring (Johansson 1996; the short proofs of Molloy, Bernshteyn and Martinsson are the model). A counting argument of half a page gives it here, and this is the factor log d in the theorem.

The full argument with all the numbers is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh angular_resolution --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=angular_resolution  result : Claim  (Claim as defined in conjectures/angular_resolution/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 1286fdec104c7655   proof sha256: 1f820af5d957a5df   files:Statement LocalLemma Colouring Family Geometry Count CountSum Prob Triples Star Coarse Numbers Fine Finish Angle Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Geometry.lean`](Geometry.lean) | the facts (F1) to (F4), and the case of three near points | section 1 |
| [`Count.lean`](Count.lean), [`CountSum.lean`](CountSum.lean), [`Prob.lean`](Prob.lean) | the probabilities of the five patterns | section 2 |
| [`Triples.lean`](Triples.lean), [`Star.lean`](Star.lean) | how many patterns contain one point | section 2 |
| [`LocalLemma.lean`](LocalLemma.lean), [`Family.lean`](Family.lean) | the local lemma, for several kinds of events at once | section 4 |
| [`Coarse.lean`](Coarse.lean), [`Numbers.lean`](Numbers.lean) | the coarse places exist | section 2 |
| [`Colouring.lean`](Colouring.lean) | the colouring lemma for graphs without triangles | section 3 |
| [`Fine.lean`](Fine.lean), [`Finish.lean`](Finish.lean) | the fine places exist, and all angles are large | section 3 |
| [`Angle.lean`](Angle.lean) | from areas to angles, and the last small move of the points | sections 1 and 3 |
| [`Proof.lean`](Proof.lean) | from graphs to triples, and `theorem result : Claim` | introduction |
| [`Checks.lean`](Checks.lean) | four small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** No better lower bound than c/d² for all graphs was found anywhere, and no claim of one.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the paper of 1993 (OpenAlex), by title and abstract; arXiv, zbMATH Open and Zenodo, by topic;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), among them `1337isnot1337/solved-conjectures` and
  `hexagonmath.org`;
- general web searches.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Angle c/d² for every graph of maximum degree d, and graphs that allow no more than C·log d / d² | Formann, Hagerup, Haralambides, Kaufmann, Leighton, Symvonis, Welzl and Woeginger | 1990, 1993 |
| Graphs without triangles need only O(Δ/log Δ) colours, the model for the last step | Johansson; short proofs by Molloy, by Bernshteyn and by Martinsson | 1996; 2017 to 2021 |

For *planar* graphs drawn without crossings, which is a different question, the newest upper bound seen is [H. Miyata, arXiv:2309.08401](https://arxiv.org/abs/2309.08401) (2023).

**Not searched, or not readable:** the full text of the papers of 1990 and 1993 (the abstract was read); MathSciNet; Y. Okamoto's survey chapter "Angular Resolutions: Around Vertices and Crossings" (2020). If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`result.json`](result.json): the data for the front page.
