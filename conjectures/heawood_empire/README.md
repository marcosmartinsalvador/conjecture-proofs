# Heawood's empire problem on every closed surface (1890)

**Theorem.** Let m ≥ 2 and let S be any closed surface, orientable or not, with Euler characteristic χ. There is a map on S with

H(χ, m) = ⌊(6m + 1 + √((6m + 1)² − 24χ)) / 2⌋

empires, each of at most m countries, in which every two empires share a border. No map on S has more such empires.

**The whole theorem is checked in Lean.** Heawood proved in 1890 that H(χ, m) colours are enough for every map on S whose countries belong to empires of at most m countries, one colour for each empire. He conjectured that this number
cannot be lowered. The maps here need that many colours, so the conjecture is true for every m ≥ 2. It was known for the globe, the projective plane, the ring and the Klein bottle, and for 6 of the 36 classes of all other surfaces (Jackson and Ringel 1985). For m = 1 it is the map colour theorem
(Ringel and Youngs 1968; the Klein bottle is the one exception). The proof was found with Claude, which also wrote the Lean version.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 25 December 2026: [doi:10.5281/zenodo.25628071](https://doi.org/10.5281/zenodo.25628071). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Heawood's empire problem on every closed surface", conjecture-proofs, 25 December 2026, [doi:10.5281/zenodo.25628071](https://doi.org/10.5281/zenodo.25628071).

| | |
|---|---|
| Kind | Full |
| Outcome | Proved for every m ≥ 2 and every closed surface |
| Source | P. J. Heawood, "Map-colour theorem", Quart. J. Math. 24 (1890), 332–338; restated in B. Jackson and G. Ringel, "Heawood's empire problem", [J. Combin. Theory Ser. B 38 (1985), 168–178](https://doi.org/10.1016/0095-8956(85)90082-6) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (25 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

On an ordinary map, neighbouring countries get different colours, and four colours are always enough. In 1890 Heawood asked what happens when a country may have colonies: an *empire* consists of up to m separate countries, and all of them must get the same colour.
He asked this on the globe and also on other closed surfaces, such as the surface of a ring, of a pretzel with many holes, or the one-sided Klein bottle.

By a short counting argument Heawood found a number of colours that is always enough, the number H(χ, m) above. The Euler characteristic χ says which surface it is, up to being one-sided: χ = 2 for the globe, 0 for the ring, and 2 − 2g for a surface with g holes.
For example, on the globe with empires of two countries the number is 12, and Heawood drew twelve empires of two countries each, any two of which share a border. So twelve colours are needed there. He conjectured that his number is always the right one.

The case of ordinary countries, m = 1, became the famous map colour theorem and was settled by Ringel, Youngs and others in 1968. For real empires, m ≥ 2, the question was settled for the globe, the projective plane, the ring and the Klein bottle, and for some classes of the other surfaces.
**This page settles all the rest**: on every closed surface, and for every m ≥ 2, there is a map in which H(χ, m) empires all border one another.

## The statement as printed

The paper of 1890 and that of Jackson and Ringel could not be opened for this work. The conjecture is taken from the zbMATH review of the second one (Zbl 0574.05020). There an empire is called an m-pire, E is the Euler characteristic, M is the number called m here, and κ(S, M) is
"the smallest number k of colors such that every map on S, where each empire has at most M components, is colorable by k colors". The review goes on:

> With the exception of M = 1 and E = 2 (four color problem) Heawood showed in 1890 that (1) κ(S, M) ≤ ⌊½(6M + 1 + √((6M + 1)² − 24E))⌋ holds. [...] Heawood conjectured that equality always holds in (1).

It names one exception, the Klein bottle with M = 1. The abstract of K. Noguchi, "The empire problem in even embeddings on closed surfaces", [J. Graph Theory 75 (2014), 20–30](https://doi.org/10.1002/jgt.21717), states the conjecture in the same way.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` has two halves, one for orientable (two-sided) and one for non-orientable (one-sided) surfaces:

1. for all m ≥ 2 and g ≥ 0, the largest n such that n empires of at most m countries each can all border one another on the orientable surface of genus g is H(2 − 2g, m);
2. for all m ≥ 2 and k ≥ 1, the same on the non-orientable surface with k cross-caps, with H(2 − k, m).

The words mean the following.

- **Map on a closed surface:** a finite set of flags with three moves, in the usual way. A flag is a country, one of its borders and one end of that border. The three moves go over the border, round the corner of the country, and to the other end of the border. The map is connected, every country is a disc, and at every corner point at least three borders meet.
- **Euler characteristic:** countries − borders + corner points. **Orientable:** the flags can be given two colours so that every move changes the colour. A closed surface is determined by these two data.
- **Empires:** every country belongs to one of n empires, and no empire has more than m countries. Two empires border one another if a country of one shares a border (not only a point) with a country of the other.

`Claim` speaks about empires that all border one another, and not about colours. If H(χ, m) empires all border one another, the map needs that many colours. This is what Heawood conjectured, in a stronger form. That H(χ, m) colours are always enough
is Heawood's own theorem of 1890 and is **not** in Lean; Lean contains that no more than H(χ, m) empires can all border one another. The case m = 1 is not part of the claim either.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong, among them: on the globe four countries can all border one another and five cannot; on the ring seven can and eight cannot; and there is no map with χ = 3.

## Idea of the proof

**Turning the picture round.** Put a point into every country and join two points when their countries share a border. Then the question is: draw the complete network on n labels, where each label may be used at up to m points, on a surface with as few handles (or cross-caps) as possible. Counting with Euler's formula gives
a lower bound for the number of handles, and Heawood's number is what this bound allows. So everything is a construction: for every m ≥ 2 and every n > 6m, one drawing that reaches the bound. More handles can always be added afterwards.

**One table for all pieces of the same shape.** Take the numbers modulo n as labels, and ask that the drawing looks the same from every label. Then a triangle with steps a, b, c, where a + b + c = 0, stands for n triangles x, x + a, x + a + b, and the whole drawing is a short list of such triples in which every step occurs once in each direction.
Turning one triple round, from (a, b, c) to (b, a, c), changes no join, and when its three corners lie at three different points of a label, it glues these three points into one. So the number of points of every label drops by 2. Doing this again and again leads from the largest m down to 2 or 3, with a single list of triples.

**A ladder and a head.** The list consists of a ladder, a regular pattern that grows with n, and a head whose shape is the same for all n in a class. The steps in the head are of the form z·t + c, where t grows with n.

**Repairs.** Only for a few classes does the count come out even, and these are the classes that Jackson and Ringel could do. In the others some steps have to be left out, and up to about 6n joins are missing. On orientable surfaces they are put back by rows of handles: a tube between two triangles adds six joins with one handle and no new point,
and chains of flips (replacing the diagonal of a quadrilateral by the other one) carry these six joins to the places where joins are missing. This has to work with no handle to spare. For one value of m in a class a further row is needed, in which two copies of the same join are cut open and glued crosswise, so that every label loses one point.
On non-orientable surfaces a small exchange does the same work: four triangles are replaced by six, which adds one cross-cap and three joins.

**From a table to all sizes.** The heads and the repairs were found by computer. What they have to satisfy is a finite list of conditions on numbers of the form z·t + c, and Lean proves once that a table which passes these conditions gives a correct drawing for every t from some point on. On orientable surfaces there are 24 classes
(n modulo 12, and the parity of m), covered by 96 tables, for all n ≥ 169, and n ≥ 235 when 6 divides n. On non-orientable surfaces there are 12 classes.

**Small sizes.** For the smaller n the drawings are given one by one. Most again look the same from every label. The others were found by a random search that flips borders of a surface until no join is missing, often among drawings with a rotation of order 3 to 57, which makes the search far smaller. Lean checks each of them.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run on 25 December 2026 (`tools/check_lean.sh heawood_empire --trusted-ref main`), printed:

```
ACCEPTED  slug=heawood_empire  result : Claim  (Claim as defined in conjectures/heawood_empire/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: d7db4f3b9e0daf29   proof sha256: 278b0679c7b6c822   files:Statement ... Proof (372 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The list of the 372 files is shortened here. The run took 1 hour 46 minutes on a computer with 4 processors and 16 GB of memory, three files at a time. It used a newer version of the checker than the one in this repository; the new one makes the same tests, but on several files at once. (`REVIEW.md` in the last line is the review file of the repository where the work was done.)

The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only; the finite checks are done by the kernel itself. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

This is longer than the time limit of the automatic check on GitHub, so there the proof is only compiled, and the [second checker](../../docs/verification.md#a-second-checker-not-leans-own) has not been run on it.

## Is it new?

**Fairly sure.** Known before, as far as the reviews and abstracts say:

- the globe and the projective plane for all m (Jackson and Ringel 1984 and 1983), the ring for all m (Ringel 1959, Taylor 1980 and 1981; a short proof by Wessel, 2000), and the Klein bottle for m ≥ 2 (Jackson and Ringel 1985; Borodin 1989 for m = 2). The Lean proof here does all of these again;
- on the other surfaces, with n = H(χ, m): non-orientable ones with n = 1, 4 or 7 modulo 12, and orientable ones with m even and n = 1 modulo 12, or m odd and n = 4 or 7 modulo 12 (Jackson and Ringel 1985);
- three handles and m = 2, a map with 14 empires (C. de Haes, [arXiv:1106.4235](https://arxiv.org/abs/1106.4235), 2011).

Apart from these cases, the other 21 of the 24 orientable classes and 9 of the 12 non-orientable ones were open. No later work on them was found on 24 and 25 December 2026 in arXiv, OpenAlex, zbMATH, Crossref, Zenodo, GitHub, Hexagon and the catalogues of results found with AI. Not read: the full texts of Heawood 1890, Jackson and Ringel 1985
and Wessel 2000, which could not be opened, and two queries that OpenAlex and GitHub did not answer.

## Files

| File | What it holds |
|---|---|
| [`Statement.lean`](Statement.lean) | the definitions and `Claim` |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |
| [`Checks.lean`](Checks.lean) | small facts that test the definitions |
| [`Bound.lean`](Bound.lean) | the upper bound by Euler's formula, and the reduction to one drawing for every n and m |
| [`Darts.lean`](Darts.lean), [`Flip.lean`](Flip.lean), [`Tube.lean`](Tube.lean), [`Glue.lean`](Glue.lean), [`Star.lean`](Star.lean) and others | surfaces given by triangles, flips, handles, glued borders, the exchange with a cross-cap |
| [`Cyclic.lean`](Cyclic.lean), [`Head.lean`](Head.lean), [`Table.lean`](Table.lean), [`HeadTwo.lean`](HeadTwo.lean), [`HeadMerge.lean`](HeadMerge.lean) and others | drawings that look the same from every label, the ladder, the head, and what a table has to satisfy |
| `T_*.lean`, `Ty_*.lean`, [`BestLarge.lean`](BestLarge.lean) | the 96 tables for orientable surfaces, the 24 classes, and all large n together |
| `W*.lean`, `X*.lean`, `Y*.lean`, [`Explicit.lean`](Explicit.lean), [`Sym.lean`](Sym.lean), [`BestSmall.lean`](BestSmall.lean) | the single drawings for small n, and how they are checked |
| [`Sphere.lean`](Sphere.lean), `S1.lean` to `S6.lean` | the globe |
| `R*.lean`, [`OneSidedAll.lean`](OneSidedAll.lean) | the non-orientable surfaces |
| [`TwoSidedAll.lean`](TwoSidedAll.lean) | the orientable surfaces put together |
