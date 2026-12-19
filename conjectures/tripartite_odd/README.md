# Odd cycles of length 9 and more in complete tripartite graphs: the exact conditions when the parts are large

**A partial result, machine-checked.** The complete tripartite graph
$`K_{r,s,t}`$ has three groups of r, s and t points, and an edge between every two points
of different groups. A survey of 2004 by E. J. Billington asks when its edges can be divided
among cycles of a given odd length. Lengths 5 and 7 are settled on two other pages of this
repository ([5-cycles](../tripartite_c5/), [7-cycles](../tripartite_c7/)). This page is about
every odd length L = 2k + 1 from 9 on. It proves that three simple conditions are
necessary and sufficient **whenever the smallest part is large enough** (r ≥ 2·10⁹·k⁸),
and for parts of any size that share a suitable divisor (at length 9: all multiples of 4).
It does not settle any single length completely: the bound is astronomically large, and
most small sizes stay open. **Every theorem on this page, the main one included, is checked
in Lean, with no hypotheses** (18 December 2026); only the computer search for small triples
is outside Lean. The proof
was found by OpenAI's GPT-6.3 Astra, then reviewed with Claude; the Lean formalisation was
written with Claude. The one thing Lean cannot check is that the Lean statement says what
the written proof says; it was compared with it by an AI session that did not write it.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Partial result on a question asked for every odd length greater than 3 |
| Outcome | Proved: for odd L = 2k + 1 ≥ 9 and r ≤ s ≤ t with r ≥ 2·10⁹·k⁸, $`K_{r,s,t}`$ splits into L-cycles if and only if r, s, t have the same parity, L divides rs + rt + st, and t(r + s) ≤ 2k·rs. Also proved for all sizes with a suitable common divisor. Smaller sizes in general stay open |
| Source | [E. J. Billington, "Multipartite graph decomposition: cycles and closed trails", *Le Matematiche* 59 (2004), 53–72](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/162), section 2.4 |
| Machine check | **Checked in Lean: every theorem on this page, with no hypotheses** (18 December 2026): Theorem 1 for large parts in both directions, Theorem 2, the necessary conditions and the two families on the boundary. Only the search for small triples, a computation, is outside Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the written proof by a Claude session that did not write it (2026-12-18). Before the Lean version existed, the proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read it line by line on 2026-12-12 and found no hole; its finite data and its constructions were tested by a program written from the text alone |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A *decomposition of a graph into L-cycles* is a way of dividing its edges among cycles of
length L, each edge in exactly one cycle. For the complete tripartite graph $`K_{r,s,t}`$
with r ≤ s ≤ t, three conditions are clearly needed when L = 2k + 1 is odd:

1. r, s and t are all even or all odd (every point must have even degree);
2. L divides the number of edges, rs + rt + st;
3. t(r + s) ≤ 2k·rs.

The third one comes from a count: in a cycle of odd length, the numbers of edges between
each two of the three groups are all odd, so every cycle uses at least one edge between the
two smaller groups, and there are only rs such edges. It says that the largest group may
not be too large.

For triangles the answer is classical: the three parts must have equal size. For odd
lengths above 3 Billington's survey records the question as open. For length 5 the three
conditions were conjectured to be enough by Mahmoodian and Mirzakhani in 1995, and that is
now proved ([page](../tripartite_c5/)); for length 7 they are enough together with
r + s + t ≥ 7 ([page](../tripartite_c7/)). Both of those proofs rest on tables of cases
found by computer for one length at a time.

**This page proves that for every odd length from 9 on the three conditions are enough
once the parts are large**, including the boundary case t(r + s) = 2k·rs:

> Let k ≥ 4, L = 2k + 1 and 2·10⁹·k⁸ ≤ r ≤ s ≤ t. Then $`K_{r,s,t}`$ has a decomposition
> into L-cycles if and only if r, s, t have the same parity, L divides rs + rt + st and
> t(r + s) ≤ 2k·rs.

Since the third condition forces t < 2k·r, this leaves, for each length, only finitely many
triples (r, s, t) undecided. That sentence is true but should be read with the bound in
mind: at length 9 it is r ≥ 1.3·10¹⁴, far beyond any computer search. The page also
proves a second theorem that needs no large parts, only a common divisor, a further
necessary condition that matters for very small parts, and two families on the boundary;
see [what is proved](#what-is-proved).

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. In more detail: GPT-6.3 Astra found the proof and its data, and wrote
[`PROOF.md`](PROOF.md) and the programs in [`programs/`](programs/), on 12 December 2026.
A Claude session that had written none of it then read the proof line by line, redid its
inequalities by hand, reran the author's programs, wrote its own checking program from the
text ([`checkers/`](checkers/)) and searched again for earlier work. The review found
nothing to correct in the mathematics. This page was written with Claude; `PROOF.md` is
the author's text, with the few changes listed at its end. The Lean proof was written with
Claude on 18 December 2026, in two stages (first the parts without a size bound, then the
theorem for large parts), and after each stage a Claude session that wrote none of it
checked its statement.

## The statement as printed

E. J. Billington, "Multipartite graph decomposition: cycles and closed trails",
*Le Matematiche* 59 (2004), no. 1–2, 53–72,
[journal page](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/162).
Section 2.4:

> When the cycle length 2k + 1 is odd and greater than 3, the problem of determining
> necessary and sufficient conditions for a decomposition of K_{r,s,t} into
> 2k + 1-cycles remains open.

The survey asks a question; it does not propose conditions. A complete answer at a given
length would be a list of conditions that are necessary and sufficient for every r, s, t.
This page gives that for large parts only, so it is a partial result.

## What is proved

Throughout, L = 2k + 1 ≥ 9 is odd, r ≤ s ≤ t are positive integers, and "(1)" stands for
the three conditions of the overview.

**Theorem 1 (large parts).** If r ≥ 2·10⁹·k⁸, then $`K_{r,s,t}`$ has a decomposition into
L-cycles if and only if (1) holds. Equality t(r + s) = 2k·rs is allowed, also when the
three sizes are different. *In Lean, both directions; the "only if" for all sizes.*

**Theorem 2 (a common divisor, any size).** Let m ≥ ⌊(k − 1)/2⌋ and g = 4m. If g divides
r, s and t, L·g² divides rs + rt + st, and t(r + s) ≤ 2k·rs, then $`K_{r,s,t}`$ has a
decomposition into L-cycles. When m is a power of two the divisibility condition is just
"L divides rs + rt + st". So:

- at length 9, **every triple of multiples of 4 that satisfies (1)** has a decomposition;
- at lengths 11 and 13, every triple of multiples of 8 that satisfies (1);
- at every odd length, the same holds for multiples of a suitable power of two.

*In Lean.*

**Small parts.** For small sizes (1) is not enough. Write N = (rs + rt + st)/L for the
number of cycles. Then s + t ≤ 2N is also necessary: a point of the smallest group lies on
(s + t)/2 cycles, and that cannot exceed the number of cycles. For example $`K_{2,2,8}`$ at
length 9 satisfies (1) but would need four cycles through a point of degree ten. For large
parts this extra condition holds automatically. *In Lean.*

**Two families on the boundary.** Direct constructions, for every odd L ≥ 9:
$`K_{r,(2k-1)r,(2k-1)r}`$ for every r ≥ 1, and $`K_{r,r,kr}`$ whenever (1) and the extra
condition hold. *In Lean.*

**A computation, not a theorem.** A search program found, and a separate routine
verified, a decomposition for every triple that satisfies (1) and the extra condition
with r ≤ 20 at length 9 and with r ≤ 8 at lengths 11 to 21: 2,683 triples in all. No
exception was found. *Not in Lean.*

**What is not proved.** Whether (1) together with s + t ≤ 2N is enough for all sizes. At
length 9, for instance, the triples with 21 ≤ r < 1.3·10¹⁴ that are not all multiples
of 4 are open, apart from the two boundary families.

## Idea of the proof

The proof is in [`PROOF.md`](PROOF.md), ten sections. In outline:

- **Splitting lemma.** As in the 5-cycle and 7-cycle proofs, one does not build the
  cycles point by point. Each group of points is cut into a few *blocks*, and one writes
  down "cyclic words" on the blocks: closed walks that say which blocks a cycle visits.
  If the words use every pair of blocks the right number of times, and two further tests
  hold, a classical argument with perfect matchings turns the words into honest cycles.
- **Twelve types and turning walks.** There are four types of block in each of the three
  groups. Each type carries a pattern of signs towards the other types, and a walk is
  *turning* if at every visit it enters and leaves through different signs. This is the
  property the splitting lemma needs.
- **Uniform tables.** For each of the three groups there is, at lengths 9 and 11, an
  explicit table of 64 turning walks that pass through that group once and otherwise go
  back and forth between the other two. Between each two groups a table uses all pairs of
  types equally often. A walk is lengthened by two by inserting a lap around a 4-cycle,
  which keeps it turning, so these tables give uniform tables for every odd length from 9.
  Taking the three kinds of table in the right numbers gives roughly the right number of
  edges between each two groups; the third condition says that the numbers needed are not
  negative.
- **Corrections.** The counts never come out exactly, so they must be corrected. Among the
  walks are 31 whose count vectors form an integer basis (a determinant equals −1) of the
  space of possible corrections, so every integer correction is an integer combination
  of walks. A *transfer lemma* shows how to pay for a correction with a number of whole
  tables proportional to its size, by moving one label at a time along connected "link"
  graphs.
- **Assembly.** Most of the graph is covered by many copies of the uniform tables. What
  is left is a correction whose size grows like r, while the number of tables grows like
  r². For large r there are enough tables to pay for the correction. This is where the
  bound 2·10⁹·k⁸ comes from; the proof makes no attempt to make it small.
- **Theorem 2** avoids the correction step: when the sizes have a common divisor 4m, the
  three edge counts are written as sums of *profiles* (p, q, u) with p + q + u = L, and
  for each of 38 basic profiles there is a table of 16 walks.

The finite data (the sign patterns, the tables, the basis and its inverse, the 38 profile
tables) are in two small files, [`programs/seeds.json`](programs/seeds.json) and
[`programs/blocks.json`](programs/blocks.json). They are part of the written proof; the Lean
proof carries the same data in `SeedData.lean` and `BlockData.lean`, where Lean's kernel
checks it.

## Machine check

**Every theorem on this page is checked in Lean, with no hypotheses:** the main theorem for
large parts in both directions, the second theorem, the necessary conditions with the extra
condition for small parts, and the two families on the boundary. Only the search for small
triples (section 10 of the proof) is outside Lean; it is a computation, not a theorem, and
no theorem here depends on it.

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository
on 18 December 2026 (`tools/check_lean.sh tripartite_odd --require-sandbox`, about
eighteen minutes), printed:

```
ACCEPTED  slug=tripartite_odd  result : Claim  (Claim as defined in conjectures/tripartite_odd/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: fabb3d2a5570c14b   proof sha256: 05e85c859673c37c   files:Statement Necessary Walks Lap Lift Matching SplitDefs SplitCore Split Assemble BlockCheck BlockData Blocks Profiles Common Cover Boundary1 Boundary2a Boundary2b Boundary2 SeedData Ext Vec Packet Seeds LapAt Tables LiftP Mixed Weights Arith Totals Bulk BulkLegal Estimate Forest Row TypeSolve Transfer Large Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed twice in the repository where the
work was done, once by the session that wrote the Lean proof and once by the session that
checked its statement; the Lean files here are copies of the files there, unchanged.
(`REVIEW.md` in the last line is the review file of that repository; what it found is
summarised here.) This output says that Lean's kernel accepts `result : Claim` with the
three standard axioms only, and `Claim` has no hypotheses: nothing is assumed beyond Lean
and Mathlib. Whether `Claim` says what the proof on paper says is a judgement made by
reading [`Statement.lean`](Statement.lean); see the check of the statement below and
[how results are checked](../../docs/verification.md).

**The statement** ([`Statement.lean`](Statement.lean), without its comments):

```lean
abbrev V (r s t : ℕ) : Type := Fin r ⊕ Fin s ⊕ Fin t

def part {r s t : ℕ} : V r s t → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

def HasCycleDecomposition (L r s t : ℕ) [NeZero L] : Prop :=
  ∃ (n : ℕ) (c : Fin n → Fin L → V r s t),
    (∀ k, Function.Injective (c k)) ∧
    (∀ k i, part (c k i) ≠ part (c k (i + 1))) ∧
    ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin L, s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u, v)

def Claim : Prop :=
  (∀ k r s t : ℕ, 4 ≤ k → 0 < r → r ≤ s → s ≤ t →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t →
      r % 2 = s % 2 ∧ s % 2 = t % 2 ∧ (2 * k + 1) ∣ r * s + r * t + s * t ∧
      t * (r + s) ≤ 2 * k * r * s ∧ (2 * k + 1) * (s + t) ≤ 2 * (r * s + r * t + s * t)) ∧
  (∀ k m r s t : ℕ, 4 ≤ k → (k - 1) / 2 ≤ m → 0 < r → r ≤ s → s ≤ t →
    4 * m ∣ r → 4 * m ∣ s → 4 * m ∣ t →
    (2 * k + 1) * (4 * m) ^ 2 ∣ r * s + r * t + s * t → t * (r + s) ≤ 2 * k * r * s →
      TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t) ∧
  (∀ k r : ℕ, 4 ≤ k → 0 < r →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r ((2 * k - 1) * r) ((2 * k - 1) * r)) ∧
  (∀ k r : ℕ, 4 ≤ k → 0 < r → (k % 2 = 0 → r % 2 = 0) → k + 1 ≤ 2 * r →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r r (k * r)) ∧
  (∀ k r s t : ℕ, 4 ≤ k → 2000000000 * k ^ 8 ≤ r → r ≤ s → s ≤ t →
    (TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t ↔
      r % 2 = s % 2 ∧ s % 2 = t % 2 ∧ (2 * k + 1) ∣ r * s + r * t + s * t ∧
      t * (r + s) ≤ 2 * k * r * s))
```

`HasCycleDecomposition L r s t` says that there are n sequences `c k` of L points, each of
them a cycle of $`K_{r,s,t}`$ (the L points are different, and two consecutive points, the
last and the first included, lie in different groups), such that every edge, that is
every pair of points in different groups, is a side of exactly one cycle at exactly one
place. It is the definition of the [7-cycle page](../tripartite_c7/#what-is-proved) with
the length 7 replaced by L. `Claim` has five parts, each for every k ≥ 4, so every odd
length L = 2k + 1 ≥ 9:

1. a decomposition forces (1) and the extra condition s + t ≤ 2N, here multiplied by L,
   which is the same condition once L divides rs + rt + st;
2. Theorem 2, with g = 4m and m ≥ ⌊(k − 1)/2⌋;
3. the family $`K_{r,(2k-1)r,(2k-1)r}`$;
4. the family $`K_{r,r,kr}`$, under the two conditions that (1) and the extra condition
   come to for these sizes: k odd or r even, and k + 1 ≤ 2r;
5. Theorem 1: for 2·10⁹·k⁸ ≤ r ≤ s ≤ t, a decomposition exists if and only if (1) holds,
   equality t(r + s) = 2k·rs included.

**Check of the statement.** A Claude session that wrote none of the Lean files compared
`Statement.lean` with [`PROOF.md`](PROOF.md) and with the 7-cycle page's definition, on
18 December 2026, once after each of the two stages of the Lean proof: parts 1 to 4 with
sections 1, 8 and 9, then part 5 with the theorem at the head of the proof (the first four
parts and the definition were unchanged by the second stage). To test the reading, it
proved in Lean, from `Statement.lean` alone, that `HasCycleDecomposition 7` is the 7-cycle
definition word for word; that the multiplied form of the extra condition is the condition
itself; that the hypotheses of part 4 are exactly (1) and the extra condition for the sizes
r, r, kr, and that both families lie on the boundary t(r + s) = 2k·rs; that `Claim` gives
"at length 9, every triple of multiples of 4 that satisfies (1)"; that it rules out
$`K_{2,2,8}`$ at length 9; that in the range of part 5 the extra condition holds by itself,
so part 5 agrees with part 1; and that both directions of part 5 are used at length 9 on
the sizes (R, R, R) and (R, R, R + 1) with R = 3·2·10⁹·4⁸. That file imports only Mathlib,
declares no axiom and leaves no step unproved.

**How the Lean proof is organised.** It follows sections 1 to 9 of [`PROOF.md`](PROOF.md).
Forty-one files, 11,806 lines, of which 2,740 are generated data:

| File | What it does |
|---|---|
| [`Statement.lean`](Statement.lean) | the definition and `Claim` |
| [`Necessary.lean`](Necessary.lean) | the necessary conditions: every point lies on half its degree many cycles, every cycle has a side between the two smaller groups, a point of the smallest group lies on (s + t)/2 different cycles (sections 1 and 9) |
| [`Matching.lean`](Matching.lean), [`SplitDefs.lean`](SplitDefs.lean), [`SplitCore.lean`](SplitCore.lean), [`Split.lean`](Split.lean) | the splitting lemma of section 1: the Lean proof of the 7-cycle page with the length as a parameter, then for closed words on weighted groups |
| [`Walks.lean`](Walks.lean), [`Lap.lean`](Lap.lean) | closed walks, side counts and turning; inserting a lap of the assigned square into all sixteen walks of a table keeps it a table (section 3, as section 8 uses it) |
| [`BlockCheck.lean`](BlockCheck.lean), [`BlockData.lean`](BlockData.lean), [`Blocks.lean`](Blocks.lean) | the second finite lemma of section 8: a table of sixteen walks for every positive profile of sum 9 or 11 (73 of them), each checked by Lean's kernel |
| [`Lift.lean`](Lift.lean) | clones numbered by earlier visits make a walk simple; translating on m clones covers every pair of labels equally (section 5, as section 8 uses it) |
| [`Profiles.lean`](Profiles.lean) | writing the three edge counts as sums of profiles, and reducing each profile to sum 9 or 11 (section 8) |
| [`Assemble.lean`](Assemble.lean), [`Common.lean`](Common.lean) | Theorem 2, put together |
| [`Cover.lean`](Cover.lean) | a family with the right number of L-cycles that uses every edge uses each exactly once |
| [`Boundary1.lean`](Boundary1.lean), [`Boundary2a.lean`](Boundary2a.lean), [`Boundary2b.lean`](Boundary2b.lean), [`Boundary2.lean`](Boundary2.lean) | the two families of section 9, written as explicit formulas (odd and even k for the second) |
| [`SeedData.lean`](SeedData.lean), [`Seeds.lean`](Seeds.lean) | the finite data of section 2 for the base lengths 9 and 11: the sign pattern, the laps, the three tables of 64 walks, the mixed walks, the basis of 31 walks with the inverse of its matrix, and the link forests |
| [`Ext.lean`](Ext.lean), [`LapAt.lean`](LapAt.lean) | inserting laps of a 4-cycle into a walk: period, turning, visits, side counts (section 3) |
| [`Tables.lean`](Tables.lean) | the lengthened tables use every pair of types of two groups equally often, at every odd length from 9 (sections 2 and 3) |
| [`Mixed.lean`](Mixed.lean) | the two kinds of mixed walk and their totals (section 6) |
| [`Vec.lean`](Vec.lean) | count vectors, the corrections that can occur, their size, signed sums of walks (section 4) |
| [`TypeSolve.lean`](TypeSolve.lean) | a correction on the twelve types is an integer combination of the 31 basis walks, with a bound on the coefficients (sections 2 and 3) |
| [`LiftP.lean`](LiftP.lean), [`Forest.lean`](Forest.lean), [`Row.lean`](Row.lean) | lifts with chosen clones; moving one unit between two clones along a link; a whole row moved along the link forest (section 4) |
| [`Transfer.lean`](Transfer.lean) | the transfer lemma: a correction on the labels is a signed sum of at most 1406·k² times its size many table walks (section 4) |
| [`Packet.lean`](Packet.lean) | packets of translated tables; a correction that is a signed sum of n walks is paid for by n packets (section 5) |
| [`Weights.lean`](Weights.lean), [`Arith.lean`](Arith.lean), [`Totals.lean`](Totals.lean), [`Bulk.lean`](Bulk.lean), [`BulkLegal.lean`](BulkLegal.lean) | the weights of the labels, the numbers of packets and mixed walks, and that what is left over is a correction of the right kind (section 6) |
| [`Estimate.lean`](Estimate.lean) | the size of what is left over, and that enough packets remain when r ≥ 2·10⁹·k⁸ (section 7) |
| [`Large.lean`](Large.lean) | the "if" of Theorem 1, from the above and the splitting lemma |
| [`Proof.lean`](Proof.lean) | the five parts together: `theorem result : Claim` |

Where the Lean proof differs from the text, none of it in the statement:

- Every finite fact about the data (walks turning, visits, equal counts, the inverse of the
  31-walk matrix, the link forests, the 73 profile tables) is checked by Lean's kernel. So
  nothing rests on the programs that wrote the data files or on the programs that test
  them; a wrong table would make the check fail.
- The text uses that a 31 × 31 minor has determinant −1. The Lean files carry the integer
  inverse of that matrix and check that it is the inverse.
- The transfer lemma is proved by moving one type at a time onto a single clone, along a
  forest of depth at most two in the link of that type. Its constant is 1406·k² per unit
  of a size that counts every edge twice; the text has 11,000·k² per unit of its own size.
  The bound of Theorem 1, r ≥ 2·10⁹·k⁸, is the text's; the estimates of section 7 were
  redone for the Lean definitions and hold with a large margin.
- `BlockData.lean` holds a table for each of the 73 positive profiles of sum 9 or 11, not
  only the 38 that section 8 lists: the program
  [`programs/lean_blocks.py`](programs/lean_blocks.py) takes the table of the profile in
  decreasing order from [`programs/blocks.json`](programs/blocks.json) and renames the
  groups, which removes the permutation step of section 8.

The two data files were written by programs:
[`programs/lean_blocks.py`](programs/lean_blocks.py) writes `BlockData.lean` from
`blocks.json`, and [`programs/lean_seeds.py`](programs/lean_seeds.py) writes `SeedData.lean`
from [`programs/seeds.json`](programs/seeds.json). Nothing rests on them: the kernel checks
the data from scratch. Run in `programs/`, `lean_blocks.py` writes `BlockData.lean` next to
it and `python3 lean_seeds.py > SeedData.lean` writes the other; both come out byte for byte
as the files in this folder.

### Review of the proof on paper

Before the Lean version existed, the proof on paper was reviewed in the usual way, and this
page was first published on that review (12 December 2026). Lean has since checked every
theorem, so what follows is now a second line of evidence:

- **Reading.** A Claude session that had not written the proof read every section line by
  line and redid each computation by hand, in particular every inequality of the final
  count (section 7 of the proof) and the points where the transfer lemma could fail. It
  found no gap and nothing to correct in the mathematics.
- **The author's programs, run again** ([`programs/`](programs/)): `verify.py` (the finite
  lemma of section 2: rank 31, determinant −1 at both lengths), `blocks.py` (the 38 profile
  tables), `boundary.py` (both boundary families for lengths 9 to 33), `test.py --long`
  (the whole assembly on examples, with real splitting on the smaller ones) and
  `small.cpp` (the search). All pass, and the search gives the stated 1,314, 132, 169, 189,
  250, 297 and 332 decompositions for lengths 9 to 21. A separate count of the triples
  that qualify in those ranges gives the same seven numbers, so none was skipped.
- **An independent program**, [`checkers/lead_check.py`](checkers/lead_check.py), written
  from the text of the proof. It reads the two data files and uses none of the author's
  code. It checks the finite lemmas as stated; the lengthening rules and the uniform
  tables for lengths 9 to 19; that there are exactly 38 profiles; Theorem 2 from start to
  finish on 1,512 cases, of which 342 are split down to single points and verified edge by
  edge as decompositions into cycles; both boundary families edge by edge (46 cases); and,
  on 20 triples of lengths 9 to 15, the correction step and the transfer lemma in exact
  arithmetic. Its output is in [`checkers/output/`](checkers/output/).
- **Does the checker really check?** [`checkers/lead_check_neg.py`](checkers/lead_check_neg.py)
  feeds it 14 deliberately broken variants (one sign changed, one walk replaced, a wrong
  rule, a changed matrix entry, and so on). All 14 are rejected.

**Limits.**

- The Lean statement is only as good as its match with the written proof and with the
  question; that match was judged by an AI session, and no mathematician has read the
  proof or the statement.
- The search for small triples is checked by the author's verifier and a separate count,
  not by Lean. No theorem on this page depends on it.

## Is it new?

**Fairly sure.** No paper, preprint, registry entry or public repository found states or
proves Theorem 1, Theorem 2, or a classification at any odd length from 9 on for parts of
different sizes. None states the condition t(r + s) ≤ 2k·rs for general k, or the extra
condition s + t ≤ 2N.

**What was searched.** On 12 December 2026. From 07:39 to 08:04 UTC, for the
[7-cycle page](../tripartite_c7/#is-it-new), whose question is the same: the survey and
the papers that cite it; zbMATH Open, OpenAlex and Crossref; arXiv under several wordings
and the new combinatorics papers of 2 to 11 December; GitHub, the public collections of
machine-found proofs and the registries listed in
[docs/prior-art.md](../../docs/prior-art.md); `google-deepmind/formal-conjectures` and
`google-deepmind/formal-papers`; MathOverflow and Mathematics Stack Exchange. From 09:25
to 09:32 UTC, for this page: arXiv again (twelve queries on odd cycles, long cycles and
multipartite hosts, newest first), OpenAlex (five queries, since 2019) and three web
searches. Searched again on 18 December 2026, for the Lean update: arXiv (five queries,
newest first), OpenAlex (works since 1 October 2026), zbMATH (2025 and 2026) and GitHub;
nothing new.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| $`K_{m,m,m}`$ splits into k-cycles if and only if k divides 3m² and k ≤ 3m | Cavenagh, Australas. J. Combin. 18 | 1998 |
| The question for odd lengths greater than 3 | Billington, *Le Matematiche* 59, section 2.4 | 2004 |
| For every odd m ≥ 5, $`K_{2m,2m,4m}`$ and $`K_{2tm,2tm,2(t+q)m}`$ (t ≥ 2, q ≤ 2) split into m-cycles. Seen in the docstrings of a Lean formalisation of Alspach and Gavlas, J. Combin. Theory Ser. B 81 (2001); whether the paper states them could not be checked | `google-deepmind/formal-papers` | December 2026 |
| Minimum-degree thresholds for decompositions into odd cycles. Applied to $`K_{r,s,t}`$ they give decompositions into L-cycles for all large enough triples in which t/(r + s) is below (2k − 1)/(2k + 1) by a fixed margin, with no explicit bound on "large enough" | Hou, Hu and Wang, arXiv:2610.23471; Granet, Horsley and Santrio, arXiv:2610.41266; for lengths from 73, Granet and Horsley, arXiv:2606.21548 | 2026 |
| Thresholds for even cycles in dense multipartite graphs whose parts are within a factor 2 of each other | Sun, Feng and Yu, arXiv:2610.04890 | October 2026 |
| A decomposition of $`K_{r,s,t}`$ into L-cycles gives one of $`K_{ar,as,at}`$ (blowing up each vertex) | standard | |

The minimum-degree theorems are the closest. They are far more general (they are about
all dense graphs, not only complete tripartite ones), but for $`K_{r,s,t}`$ they stop
short of the boundary: with r = s, for example, they reach t < 2r(2k − 1)/(2k + 1), which
is less than 2r, while Theorem 1 goes up to t = kr, which is the truth. They also give no
explicit bound. The proof here uses none of the results in the table.

A 2023 paper (Priyadarsini, Ann. Pure Appl. Math. 28) claims more for odd cycles in
$`K_{r,s,t}`$; its main statement omits the third condition and is false as printed (see
the [7-cycle page](../tripartite_c7/#is-it-new)).

**Reasons for doubt.** The area is active: several papers on thresholds for cycle
decompositions appeared in 2026, three of them in October, and their methods might be
pushed to the boundary for complete tripartite graphs. Nothing of the kind had been posted
on the days of the searches (12 and 18 December 2026). The bound of Theorem 1 is crude, so a later theorem with a
better bound would not be surprising.

**Not searched, or not readable:** Alspach and Gavlas (2001) and other papers behind the
ScienceDirect paywall; the chapter "Cycle decompositions" by Bryant and Rodger in the
*Handbook of Combinatorial Designs* (2007) and Horsley's survey in *Surveys in
Combinatorics 2017* (no open copy found); Semantic Scholar, Google Scholar and MathSciNet;
arXiv papers not yet listed on the day of the search. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text, with the few changes made for this page listed at its end, and a section on what it takes from the literature |
| [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and thirty-nine other `.lean` files | The Lean statement and proof; the files are listed under [machine check](#machine-check) |
| [`programs/lean_blocks.py`](programs/lean_blocks.py), [`programs/lean_seeds.py`](programs/lean_seeds.py) | The programs that wrote `BlockData.lean` from `blocks.json` and `SeedData.lean` from `seeds.json` (not needed: Lean checks the data) |
| [`programs/seeds.json`](programs/seeds.json), [`programs/blocks.json`](programs/blocks.json) | The finite data the proof uses: sign patterns, tables of walks, the basis of 31 walks, the 38 profile tables. Part of the proof |
| [`programs/verify.py`](programs/verify.py), [`programs/blocks.py`](programs/blocks.py) | The author's checks of the two finite lemmas (sections 2 and 8) |
| [`programs/boundary.py`](programs/boundary.py) | The author's check of the two boundary families of section 9, lengths 9 to 33 |
| [`programs/assembly.py`](programs/assembly.py), [`programs/test.py`](programs/test.py) | The author's implementation of the construction of sections 3 to 8 and its tests on examples |
| [`programs/small.cpp`](programs/small.cpp) | The author's search for decompositions of small triples (section 10), with its own verifier |
| [`checkers/lead_check.py`](checkers/lead_check.py) | The independent checking program written for the review, from the text of the proof. `python3 lead_check.py` takes about a minute; `--assembly` adds the correction step on 20 triples |
| [`checkers/lead_check_neg.py`](checkers/lead_check_neg.py) | The 14 broken variants that the checker must reject |
| [`checkers/output/`](checkers/output/) | Saved output of both |
| `result.json` | The data behind this result's row on the front page |

The files in `programs/` are the author's, unchanged, except `lean_blocks.py` and
`lean_seeds.py`, which were written with Claude for the Lean proof. A comment in `test.py` mentions a
program of the 5-cycle work that is not in this repository; nothing depends on it.

The Lean files are byte for byte the files that were checked. Theorem 1 is not in them.
