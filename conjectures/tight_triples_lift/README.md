# Tight Hamilton cycles for triples: every admissible number of points up to 64, and two steps to larger ones

**A partial result on the Bailey–Stevens conjecture for triples; the conjecture stays
open.** For every n from 5 to 64 that is not divisible by 3, the sets of three points
among n points can be divided among tight Hamilton cycles; Lean accepts a theorem that
says exactly this (12 December 2026). Before, this was in print up to 46, with 43
missing. Two further steps, proved on paper and **not machine-checked**, pass from m
points to 2m and, for odd t, from t points to 7t; they give infinitely many larger
orders. The first order not reached is 65. The proof and the Lean files were produced by
OpenAI's GPT-6.3 Astra; it was then reviewed with Claude, and the Lean checker was re-run
independently.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof of the two steps](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Partial result: finitely many orders and two infinite families of a conjecture made for all orders |
| Outcome | Proved in Lean: a decomposition exists for each of the 40 admissible orders from 5 to 64. Proved on paper: if one exists on m ≥ 5 points, one exists on 2m; if one exists on an odd number t ≥ 5 of points, one exists on 7t. Open: every admissible order that is not 2^a·7^b·r with r ≤ 61, starting with 65 |
| Source | [R. F. Bailey, B. Stevens, "Hamiltonian decompositions of complete k-uniform hypergraphs", *Discrete Mathematics* 310 (2010), 3088–3095](https://doi.org/10.1016/j.disc.2009.03.047), the conjecture, here for k = 3 only |
| Machine check | **The orders from 5 to 64, and nothing else.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says that a decomposition exists for every n with 5 ≤ n ≤ 64 and 3 ∤ n. The two steps are in [`PROOF.md`](PROOF.md), on paper. See [machine check](#machine-check) |
| Review | Reviewed with Claude on 12 December 2026: the Lean statement was compared with the conjecture, the Lean check was run again, the written proof of the two steps was read line by line, and both steps were rebuilt and tested by a separate program |
| New? | Fairly sure for the orders and for the sevenfold step; doubling extends a published theorem. See [is it new?](#is-it-new) |

## Overview

Take n points and all the sets of three of them. A *tight Hamilton cycle* is a way of
placing all n points on a circle; it *uses* the n sets formed by three neighbours in a
row. The question is whether the points can be placed on a circle several times so that
every set of three points is used exactly once. Each placement uses n sets, so n must
divide the number of sets, n(n − 1)(n − 2)/6; for n ≥ 5 this means that 3 does not
divide n. Call such n *admissible*.

Bailey and Stevens conjectured in 2010 that this necessary condition is enough (their
conjecture is for sets of any size k; this page is about k = 3 only). For ordinary
graphs, where pairs take the place of triples, the corresponding statement is Walecki's
classical theorem from the 1890s. For triples it has been checked order by order:
all admissible n up to 32 by Meszka and Rosa (2009), and up to 46 except 43 according to
a paper of 2015 (see [is it new?](#is-it-new) for what could be read).

**This page adds three things.**

1. A decomposition for every admissible n from 5 to 64, checked in Lean. The orders
   43, 47, 49, 50, 52, 53, 55, 58, 59, 61 and 62 were not found in print.
2. *Doubling* (on paper): from a decomposition on m ≥ 5 points one can build one on 2m
   points.
3. *A sevenfold step* (on paper): from a decomposition on an odd number t ≥ 5 of points
   one can build one on 7t points.

Together they give a decomposition for every admissible n = 2^a·7^b·r in which r, the
part of n without factors 2 and 7, is at most 61. For example 86 = 2·43, 301 = 7·43 and
59·7^b for every b.

**What is not proved.** The conjecture. The orders reached are a thin set; the first
admissible orders not reached are 65, 67, 71, 73, 79, 83, 85. Nothing is claimed for sets
of four or more points.

## The statement as printed

The conjecture, as quoted from the authors' preprint of 13 March 2009 (the journal
version could not be opened from where this was prepared):

> Conjecture. Let n ≥ 5 and 2 ≤ k ≤ n − 2. Then there exists a Hamiltonian decomposition
> of $`K_n^{(k)}`$ if and only if $`n \mid \binom{n}{k}`$.

A recent paper restates it (Cheng, Glock and Lane,
[arXiv:2611.27781v1](https://arxiv.org/abs/2611.27781v1), Conjecture 48, attributed to
Bailey and Stevens):

> Let k ≥ 2 and n ≥ k + 2 such that $`n \mid \binom{n}{k}`$. Then $`K_n^{(k)}`$ admits a
> decomposition into Hamilton cycles.

Here $`K_n^{(k)}`$ is the complete k-uniform hypergraph (all sets of k points among n) and
a Hamilton cycle is a tight one: a cyclic order of all points, whose edges are the sets
of k consecutive points. "Only if" is the counting above.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean)):

```lean
def Tight (n : Nat) [NeZero n] : Prop :=
  ∃ m : Nat, ∃ cycles : Fin m → Fin n → Fin n,
    (∀ i, Function.Bijective (cycles i)) ∧
    ∀ T : Finset (Fin n), T.card = 3 →
      ∃! q : Fin m × Fin n,
        T = {cycles q.1 q.2, cycles q.1 (q.2 + 1), cycles q.1 (q.2 + 2)}

def Claim : Prop :=
  ∀ n : Nat, ∀ h : 5 ≤ n, n ≤ 64 → ¬ 3 ∣ n →
    @Tight n ⟨by omega⟩
```

`cycles i` is the i-th placement on the circle: a one-to-one map from the n positions
onto the n points. Positions are added modulo n, so `q.2 + 1` and `q.2 + 2` wrap around
the end. `Tight n` says that every set T of three points is the set of three neighbours
in a row for exactly one pair (placement, starting position). That is the conjecture's
notion for k = 3, and `Claim` is its "if" direction for all n from 5 to 64.

**On paper** ([`PROOF.md`](PROOF.md)), writing H(n) for `Tight n`:

- **Theorem A.** If m ≥ 5 and H(m), then H(2m).
- **Theorem B.** If t ≥ 5 is odd and H(t), then H(7t).
- **Corollary.** H(n) for every admissible n = 2^a·7^b·r with r ≤ 61, r prime to 14.

## Idea of the proof

**The orders up to 64.** For each order there is an explicit list of placements. Most
come from a few *starters* that are shifted around: for n = 6t + 1 the points are the
residues modulo n − 2 and two fixed points, and t starters are shifted by all residues
(for 43 points: seven starters, 41 shifts each, 287 placements); for n = 6t + 5 the
points are the residues modulo n. The starters were found by computer searches that look
for starters symmetric under x ↦ −x, which halves the work. Even orders come from the
doubling below, except 8 and 10, which are listed directly. Lean does not trust any of
this: the lists are written into the Lean files, and the kernel checks each one.

**Both steps** replace every old point by a group of new points, two for doubling, seven
for the sevenfold step, and treat the sets of three new points by the number of groups
they touch.

*Three groups.* Run through an old placement several times, giving the points of
position i in lap l the label l + a·w_i (doubling) or l + a·w_i + b·w_i² (sevenfold),
where w_i is a digit attached to the position such that three neighbouring digits are
always different. A set on three groups pins down the old placement and position, and
then its three labels pin down a, b and the lap, because a line (or a parabola) is
determined by its values at two (or three) points. So each such set is used once.

*Doubling, two groups.* What is left are a whole pair with one point of another pair.
Write the old points in Walecki's zigzag 0, −1, 1, −2, 2, … with one extra point ∞,
shift it by every residue, and replace each point by its pair. The pairs are written in
the order 0, 1 or 1, 0 by a simple rule that depends on the parity of m. A count of
steps shows each whole pair meets each single point exactly once.

*Sevenfold, one or two groups.* Walecki's theorem arranges the groups in rings so that
every two groups are neighbours in exactly one ring. On a ring, a placement of all 7t
points is built from a short pattern of seven labels and seven heights that moves around
the ring one or two places at a time, stepping back and forth so that three neighbours
in a row never touch three groups. The key point is that what happens between two
neighbouring groups is the same finite list at every place of every ring, whatever the
length: 294 sets of three for an ordinary ring and 329 for one special ring that also
takes care of the sets inside a single group. A small table of patterns, found by
computer, makes these lists come out exactly right, and checking that is a finite
computation.

## Machine check

**Checked in Lean: a decomposition exists for every admissible order from 5 to 64. Not
checked in Lean: Theorems A and B and the corollary.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
12 December 2026 (`tools/check_lean.sh tight_triples_lift --trusted-ref main`), printed:

```
ACCEPTED  slug=tight_triples_lift  result : Claim  (Claim as defined in conjectures/tight_triples_lift/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 975753dfce008adc   proof sha256: 3a0c9fae33db66f4   files:Statement Check Sound Data34 Data41 Data46 Data50 Data53 Data56 Data59 Data62 Data64 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

(`REVIEW.md` in the last line is the name the checker gives to the review of the
statement; for this result, that reading is under [what is proved](#what-is-proved).)
This output says that Lean's kernel accepts `result : Claim` with the three standard
axioms only.

**How the Lean proof is organised.**

| File | What it does |
|---|---|
| [`Statement.lean`](Statement.lean) | the definition and `Claim` |
| [`Check.lean`](Check.lean) | a function that reads a list of placements, packed six bits per point, and returns a non-zero number only if no point repeats in a placement and no set of three is used twice |
| [`Sound.lean`](Sound.lean) | the proof that a non-zero answer, together with the right number of placements, implies `Tight n` |
| [`Data34.lean`](Data34.lean) to [`Data64.lean`](Data64.lean) (nine files) | the lists for the 40 orders, and the kernel's evaluation of the function on each |
| [`Proof.lean`](Proof.lean) | the 40 cases and `theorem result : Claim` |

**The two steps** were checked differently: the review read [`PROOF.md`](PROOF.md)'s
argument line by line, and [`scripts/check_steps.py`](scripts/check_steps.py) builds
both constructions from the description and verifies the outcome directly, set by set,
for 14, 22, 28, 44, 56, 88, 49, 77, 98, 343 and 539 points, and rejects five deliberately
broken variants ([output](scripts/output/check_steps.txt)). That is evidence, not a
machine proof.

## Is it new?

**Fairly sure for the eleven orders and for the sevenfold step. Doubling for every m
extends a published theorem whose proof could not be read.** A result for all large
orders has been announced by others, without a paper; see below.

**What was found in print** (searched on 12 December 2026, 07:40 to 08:05 UTC; the two
papers of 2025 at the end of the list were read, and the papers citing Bailey and Stevens
listed again, at 09:15 to 09:40 UTC):

- Bailey and Stevens (2010): n = 7, 8, 10, 11, 16.
- [M. Meszka and A. Rosa, *Australasian Journal of Combinatorics* 45 (2009), 291–302](https://ajc.maths.uq.edu.au/pdf/45/ajc_v45_p291.pdf):
  every admissible n ≤ 32. Read in full. The decomposition on 7 points used in the
  test program is theirs.
- Huo, Zhao, Feng, Yang and Jirimutu, *Acta Mathematica Sinica (Chinese
  Series)* 58 (2015), 965–976: "all admissible n ≤ 46 and n ≠ 43", read only through its
  zbMATH summary. The classes that summary lists do not include 37, so 37 may not be in
  print either; the two papers of 2025 below both cite it as covering every admissible n
  from 33 to 46 except 43.
- Saengchampa and Uiyyasathian, *Discrete Mathematics* 347 (2024), article 114197:
  from a decomposition on t points to one on 2t points **when t ≡ 4 or 8 (mod 12)**,
  which gives 2^m, 5·2^m, 7·2^m and 11·2^m. Read only in abstract. Theorem A here has no
  condition on m, but it is the same kind of statement, and whether their method
  already gives more could not be checked.
- [T. Sivakaran and R. Sampathkumar, "On cycle decompositions of complete 3-uniform
  hypergraphs", *Filomat* 39(5) (2025), 1683–1695](https://doi.org/10.2298/FIL2505683S):
  for ℓ ≥ 1 and m ∈ {8, 16, 20, 28, 32, 40, 44}, the sets of three points among 2^ℓ·m
  points can be divided among tight cycles **of length m** (their Theorem 1.3). Such a
  cycle passes through only m of the 2^ℓ·m points, so it is not a Hamilton cycle, and the
  paper gives no new order for the question here. The seven values of m are the
  admissible multiples of 4 up to 46, and for the cycles through all m points it quotes
  the papers above. Its introduction gives the same state of knowledge as this list:
  every admissible n ≤ 32, and every admissible n from 33 to 46 except 43. Read: the
  introduction, the three theorems and the whole section on tight cycles; the rest of
  the paper is about loose cycles.
- [J. Maheri and P. Elia, "Constructing Hamiltonian decompositions of complete k-uniform
  hypergraphs", arXiv:2504.18434](https://arxiv.org/abs/2504.18434) (2025; also in the
  proceedings of ISIT 2025): "explicit designs for all k and n prime". Read in full. Its
  cycles are **Berge cycles**, where each set only has to contain two consecutive points
  of the circle, not tight cycles: each of its classes consists of the n shifts of one
  set. For n = 7 one class is {1, 2, 4} with its shifts, in which any two points lie in
  exactly one set, whereas in a tight Hamilton cycle on 7 points two neighbours lie in two
  sets. So it answers the Berge version of the question, which was already settled (for
  sets of three by Bermond in 1978 and Verrall in 1994), and it covers none of the orders
  here, not even the prime ones 43, 47, 53, 59 and 61. The paper lists the works above
  as earlier cases of its own problem; they are about tight cycles.

No decomposition on 43, 47, 49, 50, 52, 53, 55, 58, 59, 61 or 62 points, no step from t
to 7t, and no infinite family of odd orders was found in papers, theses, zbMATH,
OpenAlex, arXiv, Zenodo, GitHub or the public collections of machine-found proofs.
Several other kinds of Hamilton cycle in hypergraphs (Berge cycles, loose cycles) and
decompositions of multipartite hypergraphs have their own literature and are different
problems.

**Announced, not published.** A talk by S. Piga
([DOI 10.14288/1.0458042](https://doi.org/10.14288/1.0458042), joint work with R. Lang
and N. Sanhueza-Matamala) announces decompositions of "every large enough" complete
k-uniform hypergraph into Hamilton ℓ-cycles whenever the divisibility conditions hold.
Its abstract gives no bound and does not say in so many words that tight cycles are
included, and no paper was available on 12 December 2026. If that theorem covers tight
cycles, the infinite families on this page are explicit constructions of something
known to exist for large orders, and the conjecture for triples is reduced to finitely
many orders, of which this page settles those up to 64 and the further ones of the form
above. The first open order would still be 65.

**Could not be read:** the journal versions of the 2010, 2015 and 2024 papers.

## Files

- [`Statement.lean`](Statement.lean): the definition and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from the eleven helper files
  listed under [machine check](#machine-check).
- [`PROOF.md`](PROOF.md): the written proof of Theorems A and B and of the corollary.
- [`scripts/check_steps.py`](scripts/check_steps.py) and
  [`scripts/output/check_steps.txt`](scripts/output/check_steps.txt): the test of the two
  steps and its output.
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Comments in ten of them say
"Generated by generate.py": that is the script that packed the lists of placements into
Lean numerals. It is not in this folder and is not needed, because the Lean files contain
the lists and Lean checks them.
