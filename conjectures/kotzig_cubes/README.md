# Splitting complete graphs into cubes: Kotzig's conditions are enough in every dimension

**Theorem.** Let d ≥ 1 and n ≥ 2. The edges of the complete graph on n vertices can be split into copies of the d-dimensional cube if and only if n ≥ 2^d, d divides n − 1, and d·2^d divides n(n − 1).

**The whole proof is checked in Lean.** Anton Kotzig asked in 1979 for which d and n this is possible. Open were the odd d > 5 with n even. In November 2026 Daniel Huang settled d = 7, 9, 21, 27 and d = 2^s − 1,
by a general theorem that covers many more d, but not d = 11, 13, 17 or 19, for example. The proof here works for every d at once. It takes two pages, and was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Splitting complete graphs into cubes: Kotzig's conditions are enough in every dimension", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/kotzig_cubes>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: the three necessary conditions are sufficient for every d and n |
| Source | A. Kotzig, "Selected open problems in graph theory", in Graph Theory and Related Topics, Academic Press, 1979, 358–367, Problem 15; the open part as printed by S. I. El-Zanati and C. Vanden Eynden, ["Decomposing complete graphs into cubes"](https://doi.org/10.7151/dmgt.1308), Discuss. Math. Graph Theory 26 (2006), 141–147, Problem 1 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 3,000 lines of Lean in 10 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source asks |
| New? | Partly anticipated: D. Huang had many of the open dimensions first. For all dimensions no proof was found anywhere. See [is it new?](#is-it-new) |

## Overview

Take n points and join every two of them by a line. Can all these lines be sorted into groups, so that each group is the skeleton of a cube? For the usual cube, with 8 corners and 12 edges, this works for 16 points: their 120 lines can be
split into 10 cubes. It does not work for 8 points: they have 28 lines, and 28 is not a multiple of 12.

The same can be asked in every dimension. The d-dimensional cube has 2^d corners, d edges at each corner, and d·2^(d−1) edges in all. So there are three things that must hold: there must be enough points for one cube (n ≥ 2^d); the n − 1 lines at each
point must come in groups of d; and the total number n(n − 1)/2 of lines must be a multiple of d·2^(d−1). Kotzig asked in 1979 for which d and n it can be done.

**The answer is: whenever these three conditions hold.** This was known when n is odd, and so for all even d (Kotzig 1981), and for d = 3 (Maheo 1980) and d = 5 (Bryant, El-Zanati, Maenhaut and Vanden Eynden 2006).
For every other odd d it was known for all large n (Wilson 1975) and for the even n in one infinite arithmetic progression (El-Zanati and Vanden Eynden 2006). Huang's theorem of November 2026 settled many of these d completely. This page settles all of them, with one construction.

## The statement as printed

The question, in the words of El-Zanati and Vanden Eynden (2006), page 142:

> In 1979, Anton Kotzig initiated interest in d-cube decompositions of complete graphs by asking for which values of d and n there exists a Q_d-decomposition of K_n (Problem 15 of [12]).

What was still open, on the same page:

> **Problem 1.** Let d > 5 be odd and let n be such that n ≡ 0 (mod 2^d) and n ≡ 1 (mod d). Show that Q_d | K_n.

Here Q_d is the d-dimensional cube, K_n is the complete graph on n vertices, and "Q_d | K_n" means that the edges of K_n can be split into copies of Q_d. The abstract of the paper calls it "a long-standing conjecture of Kotzig".

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for all natural numbers d ≥ 1 and n ≥ 2, the edges of the complete graph on n vertices can be split into d-cubes if and only if 2^d ≤ n, d divides n − 1, and d·2^d divides n(n − 1).

- The d-cube has the words of d bits as its vertices, and two words are joined when they differ in exactly one place.
- "Can be split" means: there is a set of subgraphs of the complete graph, each isomorphic to the d-cube, such that every edge lies in exactly one of them.
- Both directions are in the claim: the conditions are necessary, and they are enough. Problem 1 is the case of odd d > 5 and even n; for such n its two congruences are the same as the three conditions.
- For n = 1 there are no edges, and nothing to split. The sources also leave this case out.

Nothing is taken from the literature without proof: the cases that were known before are proved in Lean too.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: the 2-cube is the cycle of length four; the 3-cube has 8 vertices, 3 edges at each vertex and 12 edges in all; 16 points can be split into 3-cubes, 9 points into
squares and 2 points into the 1-cube; 8 points cannot be split into 3-cubes, nor 5 points into squares.

## Idea of the proof

**When n is odd**, Kotzig's method works: put the corners of one cube on suitable numbers, and turn it around a circle of n points. What follows is for n even. Then d is odd and n = 2^d·t.

**Many cubes at once.** Arrange the points in t levels, and give the points of each level the names of the 2^d words of d bits, added place by place without carrying. Take d words that are *independent*, which means that no sum of some of them is zero.
If every point of a level is joined to its sums with these d words, the result is a disjoint union of d-cubes. So on one level it is enough to split the 2^d − 1 nonzero words into independent groups of d. A classical theorem of Edmonds (1965) says
when this is possible, and it nearly always is, as soon as the number of words is a multiple of d. The same can be done with cubes that go across two levels, or four.

**The remainders.** The number of words on one level, or between two levels, is not a multiple of d. So one first uses some cubes that go across levels, chosen so that what is left is a multiple of d everywhere. When t is small (t < d) one simple
pattern does it. This part is also in Huang's paper.

**The new step.** For larger t, one adds d new levels at a time to the t₀ levels already done, where t₀ < d is the remainder of t. All lines inside the old levels are already used: they are the *hole*. The difficulty is to correct the remainders
between old and new levels without touching the hole. Number the new levels by 0, 1, …, d − 1 around a circle, and give each old level x a partner, the new level with the same number x. For every other new level s let y = 2x − s, the mirror image of s in x.
Now take cubes across four levels in a ring: old x, s, y, new x, and back to old x. One group of words is used on two opposite sides of the ring, and a second group on the other two sides; together the two groups are d independent words. With s running over the circle, this corrects
all the remainders at the old levels. What it spoils between the new levels, and what was wrong there before, is corrected by cubes across two levels p and q, with words that belong to the midpoint of p and q on the circle (it exists because d is odd). No word is used twice at the same place,
and afterwards everything left is a multiple of d. Then Edmonds' theorem does the rest.

**All n.** Lines between two different blocks of d new levels can be split into cubes by the method for odd n. For d = 3 there is too little room for the new step, and an explicit list of 55 cubes takes its place.

The full argument with all the numbers is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh kotzig_cubes --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=kotzig_cubes  result : Claim  (Claim as defined in conjectures/kotzig_cubes/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: a5d01572cafd407a   proof sha256: 1302b66ae2cfcf7a   files:Statement Basic Label Split Orbit Base Hole Three Glue Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Basic.lean`](Basic.lean) | the three conditions are necessary; joining decompositions together | introduction |
| [`Label.lean`](Label.lean) | the numbering of the cube; odd n; lines between two blocks | section 1 |
| [`Split.lean`](Split.lean) | Edmonds' theorem in the form needed, and the splitting lemma | section 2 |
| [`Orbit.lean`](Orbit.lean) | cubes across one, two and four levels | section 3 |
| [`Base.lean`](Base.lean) | n = 2^d·t₀ with t₀ < d | section 4a |
| [`Hole.lean`](Hole.lean) | the new step | section 4b |
| [`Three.lean`](Three.lean) | the list of 55 cubes for d = 3 | section 4c |
| [`Glue.lean`](Glue.lean), [`Proof.lean`](Proof.lean) | all n, and `theorem result : Claim` | section 4d |
| [`Checks.lean`](Checks.lean) | small tests of the definitions; not used in the proof | |

Before the Lean version, a program ([`hole_step.cpp`](hole_step.cpp)) built the new step and checked that every line is used exactly once and that every piece is a cube, for d = 5, 7, 9 and 11. For d = 11 these are
47,103 cubes with 530,568,192 lines in all, on 34,816 points. [`three.py`](three.py) finds and checks the list for d = 3.

## Is it new?

**Partly anticipated.** Daniel Huang had the answer for many of the open dimensions four weeks earlier. No proof for all dimensions was found anywhere.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The conditions are necessary; they are enough for odd n, and so for even d | A. Kotzig | 1981 |
| d = 3 | M. Maheo | 1980 |
| d = 5 | D. Bryant, S. I. El-Zanati, B. Maenhaut and C. Vanden Eynden | 2006 |
| The step with a hole for d = 3 | P. Adams, D. Bryant, S. I. El-Zanati and C. Vanden Eynden | 1997 |
| Every d, all large n | R. M. Wilson | 1975 |
| Every odd d, an infinite arithmetic progression of even n; lines between two blocks; the use of independent sets of words | S. I. El-Zanati, M. Plantholt and C. Vanden Eynden | 1996 to 2006 |
| **d = 7, 9, 21, 27 and every d = 2^s − 1, for all n** | **D. Huang, ["Decomposing complete graphs into 7-cubes and 9-cubes"](https://doi.org/10.5281/zenodo.24635265)** | 28 November 2026 |

Huang's Theorem 7 is general. It settles every odd d for which a certain inequality between numbers computed from d holds. By our count these are 141 of the 197 odd numbers from 7 to 399, among them 7, 9, 15, 21, 27, 31, 33 and 35. Among the others are 11, 13, 17, 19, 23, 25 and 29.
His treatment of small n (his Lemma 4) is the same as section 4a here. For large n he starts from a hole whose number of points is a power of two, and this is where some d are lost. The step with a hole of any size, section 4b, is what is new here.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 1981, 2005 and 2006 (OpenAlex); arXiv, zbMATH Open and Zenodo, by topic;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Not searched, or not readable:** the full text of the papers of 1979 and 1981 (they are quoted from the paper of 2006); MathSciNet; the full text of P. Adams, D. Bryant, S. I. El-Zanati and C. Vanden Eynden,
["d-Cube decompositions of K_n\\K_m"](https://doi.org/10.1007/BF01202232), Graphs and Combinatorics 13 (1997), 1–7, which treats the complete graph with a hole. By its abstract it settles d = 3 and some cases where d is a power of two, so it does not touch the odd d > 3.
If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`hole_step.cpp`](hole_step.cpp), [`three.py`](three.py): the programs.
- [`result.json`](result.json): the data for the front page.
