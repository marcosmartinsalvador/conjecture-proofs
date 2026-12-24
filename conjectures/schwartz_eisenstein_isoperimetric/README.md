# Good colourings of Schwartz's triangulated spheres: at least 3h(β) folds

**Partial result, checked in Lean.** Every good colouring of every triangulated sphere
𝒯(β) has at least 3h(β) folds. This is the best possible general lower bound: it sharpens
the constant 3 of Schwartz's Theorem 1.2 to 9/2, which is attained. A stronger bound is
proved on one family of spheres. Schwartz's Conjectures 1.3 and 1.4 themselves stay
open; nothing here settles either of them.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 5 December 2026: [doi:10.5281/zenodo.24858417](https://doi.org/10.5281/zenodo.24858417). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Good colourings of Schwartz's triangulated spheres", conjecture-proofs, 4 December 2026, [doi:10.5281/zenodo.24858417](https://doi.org/10.5281/zenodo.24858417).

| | |
|---|---|
| Kind | Partial result |
| Outcome | Two lower bounds proved; both conjectures stay open |
| Source | [R. E. Schwartz, "Continued Fractions and the 4-Color Theorem", arXiv:2208.05254v7 (9 January 2026), J. Exp. Math. 1 (2025), Conjectures 1.3 and 1.4 and Theorem 1.2](https://arxiv.org/abs/2208.05254) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the conjunction of six statements: everything [`PROOF.md`](PROOF.md) proves about good colourings; 34 files. Not in Lean: Schwartz's own remark on which spheres his theorem is about, and two real-number restatements ([below](#what-is-not-machine-checked)). See [machine check](#machine-check) |
| Review | The written proof was read line by line on 3 December 2026 by two sessions that did not write it; neither found a hole. The Lean statement was compared with the paper and with the written proof on 4 December 2026 by two further sessions that wrote none of the Lean files. All of these are AI sessions, not mathematicians |
| Earlier work (not from here) | The case β = n of the first bound, f ≥ 3n on 𝒯(n): L. Fernando, E. Dhananjaya, R. Ranasinghe, D. Priyadarshani, [arXiv:2611.12065](https://arxiv.org/abs/2611.12065), Theorem 1.1 (9 November 2026) |
| New? | Partly anticipated: the case β = n of the first bound was published first (row above). Beyond that case, fairly sure. See [is it new?](#is-it-new) |
| Who did the work | AI models of Anthropic. The two written proofs were found by Claude Opus 5.5; they were put together, and reviewed twice, by Claude Fable 5.2 sessions. The Lean statement of the bound is by Claude Opus 5.5, the other five statements by Claude Fable 5.2; the Lean proofs are by Claude Opus 5.5 sessions directed by a Claude Fable 5.2 session |

## Overview

Take the equilateral triangulation of the plane and fold it up into a sphere: for each
nonzero Eisenstein integer β, Schwartz glues the plane by the rotations of order 3 about
the points of a larger lattice β·ℤ[α]. The result, 𝒯(β), is a triangulated sphere with
2N(β) triangles, where N(β) = |β|²; every vertex has six triangles round it, except three
vertices that have two. Schwartz colours the triangles black and white so that round every
vertex the black and the white triangles are equally many modulo 3 (a *good colouring*; it
is another form of a proper 4-colouring of the vertices). A *fold* is an edge between a
black and a white triangle, and he measures a colouring by η = f²/(number of triangles),
where f is the number of folds: a kind of isoperimetric ratio, the squared length of the
black-white boundary over the area.

He conjectured that η can always be kept bounded (Conjecture 1.4) and that along spheres
of a certain kind it cannot go below φ⁶ ≈ 17.94, where φ is the golden ratio
(Conjecture 1.3). The one general lower bound he proved is η ≥ 3 (Theorem 1.2).

**What is proved.**

1. Every good colouring of every 𝒯(β) has at least 3h(β) folds, where h(β) is the graph
   distance between two of the three special vertices (h(a + bα) = a + b when a, b ≥ 0).
   Since h(β)² ≥ N(β), this gives η ≥ 9/2 for every good colouring of every 𝒯(β). Equality
   holds only when β is a unit times a positive integer n and f = 3n, and it is attained on
   every 𝒯(n). So 9/2 is the best constant in Schwartz's Theorem 1.2, given his remark that
   the spheres of that theorem are exactly the 𝒯(β) ([below](#what-is-not-machine-checked)).
2. Along the family β = 1 + nα, every good colouring has at least (9n + 3)/2 folds (and
   (9n + 4)/2 for even n), so η is at least about 81/8 ≈ 10.1 there.

The proof also gives that f and N(β) have the same parity, and that 𝒯(β) has 2N(β)
triangles; both are in Lean as well.

**What is not proved.** Either conjecture. Both bounds are lower bounds, so they say
nothing about Conjecture 1.4, which asks for colourings with small η. And 9/2 in general,
or 81/8 on one family, is far from the φ⁶ of Conjecture 1.3. Whether the least number of
folds on 𝒯(1 + nα) grows like n or faster is not known.

The case β = n of the first bound, f ≥ 3n on 𝒯(n), is Theorem 1.1 of Fernando,
Dhananjaya, Ranasinghe and Priyadarshani, who also show that 3n is attained; so it already
followed from their paper that no constant above 9/2 can replace 3 in Schwartz's theorem.
Their method uses the special shape of 𝒯(n). What is new here is the bound for every β,
by a different argument, and the bound on 𝒯(1 + nα).

## The statement as printed

R. E. Schwartz, "Continued Fractions and the 4-Color Theorem", arXiv:2208.05254v7
(9 January 2026; version 1 of 10 August 2022), published in J. Exp. Math. 1 (2025),
149–168. Quoted from the TeX source of version 7, Section 1.2; theorems and conjectures
share one counter there.

> **Theorem 1.2.** Let $`\mathcal C`$ be any good coloring of any triangulation with degree
> sequence $`6,...,6,2,2,2`$. Then $`\eta(\mathcal C)\ge3`$.

> **Conjecture 1.3.** Suppose $`\{\mathcal G_n\}`$ is any infinite sequence of distinct
> colorings of primitive sphere triangulations with degree sequence $`6,...,6,2,2,2`$. Then
> $`\liminf_{n\to\infty}\eta(\mathcal G_n)\ge\phi^6`$.
>
> Here *primitive* means that the triangulation has the form $`\mathcal T(\beta)`$ for a
> primitive Eisenstein integer $`\beta`$.

> **Conjecture 1.4.** There is a constant $`\Omega`$ with the following property. For any
> triangulation $`\mathcal T`$ with degree sequence $`6,....,6,2,2,2`$ there is a good coloring
> $`\mathcal C`$ of $`\mathcal T`$ with $`\eta(\mathcal C)<\Omega`$.

The definitions, in other words than the paper's. An Eisenstein integer is a + bα with a, b
integers and α = (1 + i√3)/2; it is primitive when a and b are coprime. The Eisenstein
integers are the vertices of the equilateral triangulation 𝒯 of the plane. For β ≠ 0,
G_β is the group generated by the rotations of order 3 about the points β·u (u an
Eisenstein integer), and 𝒯(β) = 𝒯/G_β. A good colouring paints each triangle black or white
so that round each vertex the number of black triangles is congruent mod 3 to the number of
white ones: 0, 3 or 6 black at a vertex of degree 6, one of each at a vertex of degree 2.
The fold count f is the number of edges between a black and a white triangle, and
η = f²/F with F the number of triangles. φ = (1 + √5)/2, so φ⁶ = 17.944…. Schwartz states
in his Section 1.2, without proof, that the triangulations of the sphere with degrees
6, …, 6, 2, 2, 2 are exactly the 𝒯(β).

The follow-up paper arXiv:2611.12065 (November 2026) restates both conjectures as open (its
Conjectures B and C).

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), 166 lines, importing only Mathlib).
`Claim` is the conjunction of six statements:

| Part | Says | Proved in |
|---|---|---|
| `BoundClaim` | for every β ≠ 0 and every good colouring of 𝒯(β): f ≥ 3h(β) and f² ≥ 9N(β) | [`Main.lean`](Main.lean) |
| `FaceCountClaim` | 𝒯(β) has 2N(β) faces, for every β ≠ 0 | [`FaceCount.lean`](FaceCount.lean) |
| `ParityClaim` | f ≡ N(β) (mod 2) | [`Parity.lean`](Parity.lean) |
| `EqualityClaim` | f² = 9N(β) only if β is a unit times a positive integer n and f = 3n | [`Equality.lean`](Equality.lean) |
| `AttainClaim` | for every n ≥ 1, some good colouring of 𝒯(n) has f = 3n | [`Attain.lean`](Attain.lean) |
| `Theorem2Claim` | for β = 1 + nα, n ≥ 1, every good colouring has 2f ≥ 9n + 3, and 2f ≥ 9n + 4 if n is even | [`Thm2.lean`](Thm2.lean) |

With `FaceCountClaim`, the second inequality of `BoundClaim` is η ≥ 9/2, and
`EqualityClaim` and `AttainClaim` say exactly when η = 9/2.

How `Statement.lean` models the paper:

- **The lattice.** A pair of integers (x, y) stands for x + yα, with α² = α − 1, so
  ω = α² = (−1, 1) is the rotation by 120 degrees. Edges of 𝒯 are pairs of lattice points
  that differ by one of the six units, faces are triples of pairwise adjacent points; these
  are exactly the unit triangles. h(x + yα) = max(|x|, |y|, |x + y|) is the graph distance
  from 0, and N(x + yα) = x² + xy + y².
- **The quotient.** G_β is given by its generators, as in the paper: the rotations by ω
  about the points β·u. The faces, edges and vertices of 𝒯(β) are the classes of faces,
  edges and points of 𝒯 under the equivalence relation generated by one such rotation,
  which are the orbits of G_β.
- **The rule at a vertex.** The faces round a vertex of 𝒯(β) are the classes of the faces of
  𝒯 at one of its lifts. This is the rule on the sphere, as in the paper: at one of the
  three special vertices there are two such classes, one black and one white. (The same
  rule read in the plane, where each of those two faces appears three times round the
  lift, would demand nothing.) A review proved, and computed for all β with N ≤ 30, that
  this set has six classes at every other vertex and two at the special ones.
- **Colourings and folds.** A colouring is any map from the classes to {black, white}; only
  its values on faces are read. A fold is an edge class whose two faces have different
  colours, and f is the number of fold classes. (Lean's count of an infinite set would be 0;
  the bound f ≥ 3h(β) ≥ 3 itself asserts that the count is a true one.)
- **Units.** "A unit times n" allows all six units, so a negative integer β is covered.
- **Natural numbers.** `Theorem2Claim` is stated in ℕ without subtraction or division: for
  odd n the number 9n + 3 is even, for even n the number 9n + 4 is, so 2f ≥ 9n + 3 is
  f ≥ (9n + 3)/2.
- **Existence.** `AttainClaim` says that some good colouring of 𝒯(n) has 3n folds; the
  written proof names it (the two-sided colouring, folded along the three sides).

Two reviews compared these definitions with the TeX of the paper and with `PROOF.md`,
definition by definition, and computed small cases with the Lean definitions (least fold
counts for every β with N ≤ 9, and every good colouring for every β with N ≤ 13): no
mismatch was found. Those reviews were made by AI sessions; no mathematician has compared
the Lean statement with the paper.

<a id="what-is-not-machine-checked"></a>**What is not machine-checked.**

- Schwartz's remark that every triangulation of the sphere with degrees 6, …, 6, 2, 2, 2 is
  a 𝒯(β). He states it without proof; it is not proved here, and Lean does not state it. Only
  one sentence depends on it: that 9/2 is the best constant in his Theorem 1.2, which is
  about all such triangulations. Everything in `Claim` is about the spheres 𝒯(β). A sketch of
  why the remark is true is in [`PROOF.md`](PROOF.md), section 0.2.
- The real-number forms η ≥ 9/2 and liminf η ≥ 81/8 on 𝒯(1 + nα). They are one-line
  consequences of `BoundClaim`, `FaceCountClaim` and `Theorem2Claim`, and are not stated in
  Lean.

## Idea of the proof

**The bound f ≥ 3h(β)** (`PROOF.md`, section 1). Round an ordinary vertex a good colouring
has 0, 3 or 6 black triangles, and this leaves only four patterns of folds at the vertex:
none, a straight line, an "arrow" of four folds, or a star of six. At each of the three
special vertices both edges are folds. In every case each vertex has an even number of fold
edges, so the folds form a graph with all degrees even (Lemma 1).

Unfold the colouring to the plane and fold the plane flat along the folds: this gives a map
from the plane to itself that is an isometry on each triangle and reflects across each
fold. It does not change under G_β (Lemma 2). From this, each region cut out by the folds is
an open disc (Lemma 3, by a Gauss–Bonnet count of the turning along its boundary), and so
the graph of folds is connected (Lemma 4). It therefore has a closed walk that uses each
fold once and passes through the three special vertices. Those vertices are pairwise at
distance h(β) on the sphere (Lemma 5), so the walk has length at least 3h(β).

**The bound on 𝒯(1 + nα)** (`PROOF.md`, section 2). Round each special vertex X, take the
"ring" of edges joining the vertices at distance r from X to those at distance r + 1. For
r < n the ball of radius r + 1 round X is a hexagonal ball of the plane divided by the
rotations about a lift of X, and walking a third of the way round the band between radii r
and r + 1 composes the reflections in the folds crossed into a rotation by 120 degrees.
So every ring has an even number of folds, at least 2, and exactly 2 only when the folds are
the two ray edges of X at that radius (Lemma A). On 𝒯(1 + nα) the distances to the three
special vertices add up to 2n + 1 at every other vertex, so an edge lies in at most two of
the 3n rings, and the ray edges of X toward Y lie in the rings of Y (Lemma B). Hence two
"opposite" rings cannot both have only 2 folds, and counting gives 2f ≥ 9n + 3.

The parity f ≡ N(β) comes from counting edge-ends of black triangles: there are N black and
N white triangles, because the folding map covers each triangle of the plane equally often
in black and in white.

**The Lean proof** takes other routes in places. For the bound, it does not formalise the
plane topology of Lemmas 2 to 4: a finite holonomy argument (crossing a fold acts by a
reflection in a dihedral group of order 6, and a discrete Poincaré lemma on the faces of 𝒯
gives a potential) shows that the three special vertices lie in one component of the fold
graph, and a counting lemma on multigraphs with even degrees replaces the closed walk. For
Theorem 2 it uses a developing map with values in lattice isometries, a coordinate
description of the bands and an abstract counting lemma; for the parity, signed areas.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed, on 4 December 2026, in the repository
where the work was done (the Lean files were then copied here unchanged):

```
ACCEPTED  slug=schwartz_eisenstein_isoperimetric  result : Claim  (Claim as defined in conjectures/schwartz_eisenstein_isoperimetric/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 84fe50cbd3fd33d6   proof sha256: 7e20fe6ed6db9924   files:Statement Lattice Cells Group Orbit Local Finite Euler Graph Degree Dist Poincare Holonomy NoTwo Reach Main FaceCount Affine Develop ParityCount ParityDev Parity Equality Attain RingDef Ring Embed Rays SumDist2 SumDist Mult Count Thm2 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms
beyond the three standard ones, and which versions were used. It does not say that `Claim`
is a faithful reading of the source; that was compared in separate reviews, and the reading
choices are listed above. See [how results are checked](../../docs/verification.md).

The bound alone (`BoundClaim`, then called `Claim`, 17 files) was accepted first, earlier
on 4 December 2026; the other five parts were added the same evening, with every earlier
definition unchanged.

**How the Lean proof is organised.**

| Files | What they prove | `PROOF.md` |
|---|---|---|
| [`Lattice.lean`](Lattice.lean), [`Cells.lean`](Cells.lean) | arithmetic of the Eisenstein lattice; the faces and edges of 𝒯 by coordinates | section 0.1 |
| [`Group.lean`](Group.lean), [`Orbit.lean`](Orbit.lean) | G_β as the maps z ↦ ωᵏz + t with t in (1 − ω)β·ℤ[α]; its orbits and stabilisers | Lemma 0 |
| [`Local.lean`](Local.lean), [`Degree.lean`](Degree.lean) | the four patterns at a vertex; every vertex has an even number of folds | Lemma 1 |
| [`Finite.lean`](Finite.lean), [`Graph.lean`](Graph.lean), [`Euler.lean`](Euler.lean) | the fold graph as a finite multigraph; even degrees and three vertices pairwise at distance ≥ h in one component force at least 3h edges | Lemma 4 and the proof of Theorem 1 |
| [`Dist.lean`](Dist.lean) | the special vertices are pairwise at distance ≥ h(β) | Lemma 5 |
| [`Poincare.lean`](Poincare.lean), [`Holonomy.lean`](Holonomy.lean), [`NoTwo.lean`](NoTwo.lean), [`Reach.lean`](Reach.lean) | the three special vertices lie in one component of the fold graph | in place of Lemmas 2 to 4 |
| [`Main.lean`](Main.lean) | `BoundClaim` | Theorem 1 |
| [`FaceCount.lean`](FaceCount.lean) | `FaceCountClaim` | section 0.1 |
| [`Affine.lean`](Affine.lean), [`Develop.lean`](Develop.lean) | lattice isometries; developing maps and their G_β-equivariance | Lemma 2 |
| [`ParityDev.lean`](ParityDev.lean), [`ParityCount.lean`](ParityCount.lean), [`Parity.lean`](Parity.lean) | equally many black and white faces; `ParityClaim` | proof of Theorem 1, parity |
| [`Equality.lean`](Equality.lean), [`Attain.lean`](Attain.lean) | `EqualityClaim`, `AttainClaim` | Corollary |
| [`RingDef.lean`](RingDef.lean), [`Ring.lean`](Ring.lean) | the bands round a point; the ring lemma | Lemma A |
| [`Embed.lean`](Embed.lean), [`SumDist2.lean`](SumDist2.lean), [`SumDist.lean`](SumDist.lean), [`Mult.lean`](Mult.lean), [`Rays.lean`](Rays.lean) | embedded balls, the distance-sum identity, at most two rings per edge, the rays | Lemma B |
| [`Count.lean`](Count.lean), [`Thm2.lean`](Thm2.lean) | the final count; `Theorem2Claim` | proof of Theorem 2 |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |

**Reviews.** Four sessions that did not write what they read:

1. *First review of the written proof, 3 December 2026*, by the session that assembled
   `PROOF.md` from the text of the session that found the proofs. It compared the
   statements with the TeX of both papers, read every step twice and found no hole; it
   corrected one false side remark that the proof does not use (a range in Lemma B(iii)) and
   wrote out a direct proof that black and white faces are equally many. It also had the
   exhaustive program in [`scripts/exhaustive/`](scripts/exhaustive/) written by a session
   that saw neither the proof's programs nor its code.
2. *Second review of the written proof, 3 December 2026*, by a session with no part in the
   work, which read the proofs before opening the first review. No hole; three sentences
   that said slightly more than is proved were reworded (`PROOF.md`, section 0.3). It had
   two programs of its own written from the definitions alone (not included here): every
   good colouring of the 18 smallest triangulations, about 135 million colourings, and an
   exact solver for Theorem 2 up to n = 12. No failure.
3. *Review of the Lean statement of the bound, 4 December 2026*: compared the definitions
   with the TeX of Schwartz's Sections 1.1 and 1.2, proved and computed that the faces
   round each vertex are counted correctly, and computed least fold counts with the Lean
   definitions for small β. It did not read the Lean proofs: the kernel checked them.
4. *Review of the other five statements, 4 December 2026*: compared them with `PROOF.md`
   and enumerated every good colouring for every β with N ≤ 13 with the Lean definitions.

That the final `Statement.lean`, which joins the two reviewed sets of definitions, keeps
every one of them character for character was then checked by script, twice: by the session
that joined them and by the session that had written the five statements.

**Tests by computer** ([`scripts/`](scripts/), with what each program tests in
[`scripts/README.md`](scripts/README.md)), made before the Lean proof: every good
colouring of every 𝒯(β) with N ≤ 36 (7,681,325 colourings up to swapping the colours, no
failure), and the geometric lemmas behind Theorem 2 for n ≤ 30.

## Is it new?

**Partly anticipated: the case β = n of the first bound was published first. Beyond that
case, fairly sure.** Nobody else was found with the bound f ≥ 3h(β) for any β that is not
a unit times an integer, with η ≥ 9/2 for every 𝒯(β), with the parity f ≡ N (mod 2),
with any bound on 𝒯(1 + nα), or with any progress on Conjectures 1.3 or 1.4.

**Earlier and related work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The definitions, Theorem 1.2 (η ≥ 3) and the conjectures | R. E. Schwartz, arXiv:2208.05254 | 2022 (version 7: January 2026) |
| f ≥ 3n on 𝒯(n), attained by the two-sided colouring (so η ≥ 9/2 on 𝒯(n), and no constant above 9/2 can replace 3 in Theorem 1.2) | L. Fernando, E. Dhananjaya, R. Ranasinghe, D. Priyadarshani, "Good colorings of doubled triangles and a conjecture of Schwartz", arXiv:2611.12065v1, Theorem 1.1 | 9 November 2026 |
| The two-sided colouring is the only one with 3n folds on 𝒯(n) (the second question of that paper; not a result here) | `the-omega-institute/trureturing`, issues 34644 and 34719 and pull request 34674; Jamar Johnson, Zenodo records 24653303 and 24667952, with `alchemist2014/doubled-triangle-uniqueness` | 26 to 30 November 2026 |
| Lean definitions for 𝒯(n) | `rainwangphy/aftd-platform` | 11 November 2026 |
| The rule of a good colouring at a vertex of degree 6 is the rule of the folding model of the triangular lattice in statistical physics (the number of triangles of one kind round a vertex is a multiple of 3); the four patterns of Lemma 1 are its vertex configurations | P. Di Francesco and E. Guitter, cond-mat/9402058 and cond-mat/9406041 | 1994 |

The work on 𝒯(n) above is about 𝒯(n) only. Two of those sources use the step "every vertex
has an even number of folds" on 𝒯(n); neither uses the connectedness of the fold graph or
the distance h(β), and neither treats any β other than n. The physics papers work on the
plane or on strips, where the flat state has no fold at all; they do not treat a closed
surface, the special vertices, or a lower bound on the number of folds.

**What was searched.** On 29 November 2026, before the work began; on 3 December 2026
(09:39 to 09:59 and 11:01 to 11:29 UTC), during the two reviews, each theorem written as one
sentence; and again on 4 December 2026 from 22:48 to 23:03 UTC, before this page was
written:

- arXiv: later versions of both papers (Schwartz's is still version 7, the follow-up still
  version 1), ten phrase searches and the newest papers of the five authors;
- every work that cites either paper, through OpenAlex (two cite Schwartz's: the erratum and
  the follow-up; none cites the follow-up yet), OpenAlex phrase searches, Crossref and
  zbMATH;
- Zenodo (by phrase, by both arXiv numbers, by the paper's title, and every record of the
  author of the uniqueness note), the aiXiv corpus, Hexagon, the Palomar registry,
  `isitsolved.com`, the IRSI notes;
- GitHub code, issues, pull requests and commits by both arXiv numbers and by the terms of
  the statements, with the public collections of machine-found proofs and Left to Solve
  (`lefttosolve2/open-math-agents`: nothing on either arXiv number),
  `google-deepmind/formal-conjectures` (nothing), and the repositories named in the table;
- MathOverflow and Mathematics Stack Exchange, and a general web search.

Nothing found was new since 3 December: no new version of either paper, no new citing work,
no new record, issue or pull request on the subject.

**Not reached:** Semantic Scholar (it refused the queries), Google Scholar and MathSciNet
(no route from the machines used), the journal's pages, the Left to Solve website (its
GitHub repository was read instead), the `vibemathed.com` dataset (empty answer), the
Luminary archive (its results are drawn by script and could not be searched), and two
GitHub commit searches (rate limit). Public collections that GitHub's code index does not
list were not opened one by one; the OpenAlex and Zenodo phrase searches cover them in part.

More on what "new" means here is in [the prior-art note](../../docs/prior-art.md). No
search can show that nobody did this before; if you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`, the conjunction of the
  six statements above.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, assembled from the 32 helper files
  listed under [machine check](#machine-check).
- [`PROOF.md`](PROOF.md): the written proof (sections 1 and 2), what it takes from the
  literature, and the edits made after the reviews (section 0.3).
- [`scripts/`](scripts/): Python programs that test the lemmas and theorems on small
  cases, with their outputs; [`scripts/README.md`](scripts/README.md) says what each tests
  and how to run it. Not part of the Lean proof.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.

The Lean files are byte for byte the files that were checked. Their comments refer to
`PROOF.md` and sometimes to working notes that are not in this repository; the comments
are not part of what Lean checks.
