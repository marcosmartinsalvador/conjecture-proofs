# Simple symmetric Venn diagrams exist for every prime number of curves

**Theorem.** For every prime number n there is a simple Venn diagram of n curves with n-fold symmetry: the curves are the n turns of one closed curve about a point, each of the 2ⁿ combinations of inside and outside is one connected region, and never more than two curves meet in a point.

**The whole theorem is checked in Lean.** The number has to be prime (Henderson 1963; Wagon and Webb 2008), so such diagrams exist exactly when n is prime. Grünbaum asked about symmetric diagrams in 1975, and Griggs, Killian and Savage built them for every prime in 2004, but with many curves through one point.
Simple ones are the question of Ruskey and Weston (2005) and of Ruskey, Savage and Wagon (2006). They were known up to n = 23 only, one number at a time. The proof was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**Archived copy.** Zenodo, version 1 of 24 December 2026: [doi:10.5281/zenodo.25608250](https://doi.org/10.5281/zenodo.25608250). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Simple symmetric Venn diagrams exist for every prime number of curves", conjecture-proofs, 24 December 2026, [doi:10.5281/zenodo.25608250](https://doi.org/10.5281/zenodo.25608250).

| | |
|---|---|
| Kind | Full resolution (a construction) |
| Outcome | Proved: a simple symmetric Venn diagram exists for every prime number of curves |
| Source | F. Ruskey and M. Weston, "A survey of Venn diagrams", [Electronic Journal of Combinatorics, Dynamic Survey DS5](https://www.combinatorics.org/files/Surveys/ds5/VennEJC.html) (June 2005), [open problems](https://www.combinatorics.org/files/Surveys/ds5/VennOpenEJC.html); F. Ruskey, C. D. Savage and S. Wagon, "The search for simple symmetric Venn diagrams", [Notices of the AMS 53 (2006), 1304–1312](https://www.ams.org/notices/200611/fea-wagon.pdf) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 3,900 lines of Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source says, and asks for a little more: that the curves really cross where they meet |
| New? | Fairly sure. See [is it new?](#is-it-new) |

<p align="center"><img src="venn11.svg" width="620" alt="A Venn diagram of 11 curves with 11-fold symmetry"></p>

*The diagram that the proof gives for 11 curves. One curve is red; the other ten are its turns. It has 2,046 crossings and 2,048 regions, one for each way to be inside some curves and outside the others. The darker a region, the more curves are around it.*

## Overview

Everyone knows the Venn diagram of three circles. It has two nice properties. Every combination ("in A and B, but not in C") is one region, and the picture looks the same after a third of a turn. Can this be done with more sets? Circles are not enough for four sets, but other closed curves are, and Venn himself
drew diagrams for any number of sets. Symmetry is harder. In 1963 David Henderson noticed that n curves with n-fold symmetry are only possible when n is a prime number: 2, 3, 5, 7, 11, …

Is there one for every prime? Branko Grünbaum drew a beautiful one with five ellipses in 1975, and diagrams with seven curves followed in the 1990s. In 2004 Griggs, Killian and Savage proved that symmetric diagrams exist for every prime. But their diagrams are not *simple*: many curves run through the same point, on average about √n of them.
In a simple diagram only two curves meet at a time, as in the picture of three circles. This is what Ruskey, Savage and Wagon called the search for simple symmetric Venn diagrams, in an article that made the cover of the *Notices of the American Mathematical Society* in 2006. Computers found simple ones with 11 and 13 curves (2012 and 2014), and
with 17, 19 and 23 curves (2026). Each new number needed a new and longer search.

**This page gives one construction that works for all primes.** It needs no search. The program [`code/venn.py`](code/venn.py) builds the diagram for 19 curves, with 524,286 crossings, and checks it from scratch in less than a second.

Not settled here: how many such diagrams there are, and whether there is one for every prime with more symmetry, for example with the symmetry that exchanges inside and outside.

<p align="center"><img src="venn7.svg" width="420" alt="A Venn diagram of 7 curves with 7-fold symmetry"></p>

*A diagram with 7 curves. Seven is the one small case that the general construction leaves out; it is treated separately.*

## The statement as printed

F. Ruskey and M. Weston, "A survey of Venn diagrams", list of open problems (2005):

> Find a simple symmetric 11-Venn diagram. More generally, find a general construction for simple symmetric Venn diagrams.

F. Ruskey, C. D. Savage and S. Wagon (2006), page 1305:

> Simple Venn diagrams exist for all n, but no simple symmetric Venn diagrams are known for n > 7. On the other hand, no known condition precludes their existence for any prime n.

As recently as November 2025, S. Brenner, P. Gregor, T. Mütze and F. Verciani write in "On minimum Venn diagrams" ([arXiv:2511.09230](https://arxiv.org/abs/2511.09230)):

> The problem to find simple symmetric n-Venn diagrams is open in general.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for every prime n there is a set C₀ in the plane such that the n turns of C₀ about the origin, through 0, 1, …, n−1 times 2π/n, form a Venn diagram, and this diagram is simple.

- **Curves** are simple closed curves: images of the circle under continuous maps without self-crossings.
- **Inside and outside** of a curve: the points off the curve whose connected component in the complement is bounded, or not bounded. No theorem on curves is used to define them.
- **Venn diagram:** each of the n sets is a simple closed curve; two different ones have finitely many common points; and for each of the 2ⁿ sets S of curves, the points inside the curves of S and outside the others form a set that is not empty and connected.
- **Simple:** no point lies on three curves, and where two curves meet they really cross: all four combinations of inside and outside come as close to that point as one likes.
- **Symmetric:** the curves are the n turns of one curve. So a turn through 2π/n maps the whole diagram to itself.
- The construction gives more than `Claim` says: every curve meets each ray from the centre in exactly one point. Such diagrams are *monotone*, and by a theorem of Bultena, Grünbaum and Ruskey (1999) monotone Venn diagrams can be redrawn with convex curves.
- That n has to be prime is known and is not part of the Lean proof.

[`Checks.lean`](Checks.lean) has three small facts that would fail if a definition were wrong: the inside of a circle is the open disc, the outside is what lies beyond the closed disc, and the curves of a Venn diagram are different from each other.

## Idea of the proof

**Turning a ray.** Let a ray from the centre turn once around. At each moment it meets the n curves in some order, from the inside to the outside. When it passes a crossing, two neighbours in this order change places. So the diagram is a sequence of swaps of neighbours. It is a simple symmetric Venn diagram if
(1) after one n-th of the turn we see the first order again, with the curves renamed by a shift; and (2) each set of curves becomes the set of the innermost ones exactly once in the whole turn.

**Growing the diagram.** Start with a short sequence of swaps, in which the innermost curves always form one block of consecutive numbers (mod n). Now pull one curve across another along a stretch of the diagram, and later pull it back. This creates new regions: sets with two blocks. Pull again inside the new part, and so on. Each pull adds the sets that have one more
given block. Which pulls should be made so that each set appears exactly once? A set with several blocks could be made once for each of its blocks. So one of the blocks has to be *picked*, and the pull is made for the picked one only.

**The rule.** So the whole question becomes: for each cyclic list of block sizes with sum n, pick one block, so that the picks fit together when a block grows by one, or when the next block is split in a certain way. For n = 7 no such rule was found to exist, by a complete search. For n = 11 it exists and is unique, and its table does not look like a rule at first. The rule that works for
all primes from 11 on has two steps:

1. *Thin out.* Look at the places where blocks end. Where such places follow each other at distance 2, take away every other one. The remaining ones are at least 3 apart. This step makes half of the conditions true by itself.
2. *Take the largest gap,* with a rule for ties: if two largest gaps are separated by 4s only, or by a 3 and then 4s only, the place after one of them has priority; and in one special case a gap that is one smaller than the largest wins.

That there is never more than one place with priority is a parity argument: two of them would make n even. That the picks fit together is a check of about ten cases.

The full argument is in [`PROOF.md`](PROOF.md), about three pages.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh simple_symmetric_venn --trusted-ref main --require-sandbox`, about three minutes), printed:

```
ACCEPTED  slug=simple_symmetric_venn  result : Claim  (Claim as defined in conjectures/simple_symmetric_venn/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 09561ded07aa07e9   proof sha256: 2d17d78bae390b56   files:Statement Rule Moves Flip Choose Star Sweep Diagram Walk Grow Count Closed Elect Small Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source says is a judgement made by reading [`Statement.lean`](Statement.lean) next to it.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Star.lean`](Star.lean) | curves r = f(angle): inside, outside, simple closed curve | section 1 |
| [`Sweep.lean`](Sweep.lean), [`Diagram.lean`](Diagram.lean) | from the places of the curves at each time to the diagram | section 1 |
| [`Walk.lean`](Walk.lean) | from a list of swaps to these places | section 1 |
| [`Grow.lean`](Grow.lean), [`Count.lean`](Count.lean), [`Closed.lean`](Closed.lean) | the walk; each set is created once | section 2 |
| [`Flip.lean`](Flip.lean), [`Choose.lean`](Choose.lean), [`Elect.lean`](Elect.lean) | thinning out; from the rule on lists to a pick in each set | section 3 |
| [`Rule.lean`](Rule.lean), [`Moves.lean`](Moves.lean) | the rule on lists of gaps | section 4 |
| [`Small.lean`](Small.lean) | the primes 2, 3, 5 and 7 | section 5 |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |
| [`Checks.lean`](Checks.lean) | small tests of the definitions; not used in the proof | |

Apart from Lean, [`code/venn.py`](code/venn.py) builds the diagrams for given n and checks them step by step, without using the rule: this was done for n = 2, 3, 5, 7, 11, 13, 17 and 19.

## Is it new?

**Fairly sure.** No construction for all primes was found, and no simple symmetric diagram for any prime above 23.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Symmetric diagrams need a prime number of curves | D. W. Henderson, Amer. Math. Monthly 70; first complete proof by S. Wagon and P. Webb, Amer. Math. Monthly 115 | 1963, 2008 |
| Simple symmetric diagram with 5 curves (ellipses); the question whether there are symmetric diagrams for every prime (as reported in later papers) | B. Grünbaum, Math. Magazine 48 | 1975 |
| Simple symmetric diagrams with 7 curves | B. Grünbaum; A. W. F. Edwards | 1992, 1998 |
| Symmetric diagram with 11 curves, not simple | P. Hamburger | 2002 |
| **Symmetric diagrams for every prime**, not simple | J. Griggs, C. E. Killian and C. D. Savage, [Electronic J. Combin. 11 (2004), R2](https://doi.org/10.37236/1755) | 2004 |
| For every prime, symmetric diagrams with at least half as many crossing points as a simple one | C. E. Killian, F. Ruskey, C. D. Savage and M. Weston, Electronic J. Combin. 11, R86 | 2004 |
| Simple symmetric diagrams with 11 and 13 curves | K. Mamakani and F. Ruskey ([arXiv:1207.6452](https://arxiv.org/abs/1207.6452); Discrete Comput. Geom. 52) | 2012, 2014 |
| Simple symmetric diagrams with 17, 19 and 23 curves; monotone ones with 17 and 19 | C. Dzoba ([arXiv:2609.26546](https://arxiv.org/abs/2609.26546), [github.com/dzoba/venn17](https://github.com/dzoba/venn17)), with Claude and Codex, by computer search, one of each size checked in Lean | 2026 |

The construction here does not use these diagrams, and it is not a repair of the diagrams of 2004: it does not start from chains in a partial order.

**What was searched** on 24 December 2026, before the work started, again when the proof was finished, and once more just before publishing:

- the works that cite the papers above (OpenAlex); Dzoba's repository, where the largest diagram is still the one with 23 curves; arXiv, zbMATH Open, DataCite and Zenodo, by topic;
- GitHub (code, issues and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches.

**Not opened:** Grünbaum's paper of 1975 in full, known here through later papers; MathSciNet. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/venn.py`](code/venn.py): builds the diagram for a given prime, checks it from scratch, and draws it.
- [`venn11.svg`](venn11.svg), [`venn7.svg`](venn7.svg): the pictures on this page.
- [`result.json`](result.json): the data for the front page.
