# White's conjecture: the genus of every complete tripartite graph

**Theorem (White's conjecture, 1969).** For all integers l ≥ m ≥ n ≥ 1, the smallest genus of
an orientable surface on which the complete tripartite graph $`K_{l,m,n}`$ can be drawn without
crossings is ⌈(l − 2)(m + n − 2)/4⌉.

**A known result: M. N. Ellingham, D. C. Stephens and X. Zha announced a proof of the whole
conjecture in 2017 and 2018.** No published proof of theirs was found, and papers up to
November 2026 still list the conjecture as open. This page gives a full proof that can be read,
and **the whole theorem is checked in Lean**. The proof was found by OpenAI's GPT-6.3 Astra;
the review and the Lean version were made with Claude.

> **Corrected on 22 December 2026.** Until then this page said that a proof of the whole
> conjecture was found nowhere, and that some classes of sizes had never been announced. Both
> were wrong: the searches had missed the announcements of 2017 and 2018. See
> [who had what first](#is-it-new). The same day the Lean proof, which had covered only a part,
> was completed.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [who had what first](#is-it-new)

**How to cite.** Marcos Martín Salvador, "White's conjecture on the genus of complete tripartite graphs", conjecture-proofs, 12 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/white_genus>. Somebody else had this result first, so please cite their work before this page (see below).

| | |
|---|---|
| Kind | Known result: announced as proved by Ellingham, Stephens and Zha in 2017 and 2018, without a published proof as far as we found |
| Outcome | Proved: for all integers l ≥ m ≥ n ≥ 1, the orientable genus of $`K_{l,m,n}`$ is ⌈(l − 2)(m + n − 2)/4⌉ |
| Source | A. T. White, Ph.D. thesis (Michigan State University, 1969); printed as Conjecture 1 in M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite graphs", J. Combin. Theory Ser. B 96 (2006), and as display (1) in [V. Kurauskas, "On the genus of the complete tripartite graph K_{n,n,1}", arXiv:1612.07888](https://arxiv.org/abs/1612.07888) |
| Earlier work (not from here) | **The whole conjecture, announced:** Ellingham, Stephens and Zha, at meetings of the American Mathematical Society in autumn 2017 and January 2018. **Many cases, in print:** White; Stahl and White; Craft; Kawarabayashi, Stephens and Zha; Ellingham and Stephens; Ellingham and Schroeder; Kurauskas; Lv and Chen. See [who had what first](#is-it-new) |
| Machine check | **The whole theorem**, since 22 December 2026. Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says: for all l ≥ m ≥ n ≥ 1, every drawing of $`K_{l,m,n}`$ on an orientable surface (given as a rotation system) has genus at least ⌈(l − 2)(m + n − 2)/4⌉, and some drawing has exactly that genus. See [machine check](#machine-check) |
| Review | The written proof was read line by line on 11 and 12 December 2026 by a Claude session that did not write it. The Lean statement was compared with the conjecture by Claude sessions that did not write it, last on 22 December 2026 |
| New? | No. See [who had what first](#is-it-new) |

## Overview

The complete tripartite graph $`K_{l,m,n}`$ has three sets of vertices, the *parts*, of
sizes l ≥ m ≥ n. Two vertices are joined by an edge exactly when they lie in different
parts. A graph that cannot be drawn in the plane without crossings can still be drawn
without crossings on a surface with enough handles (a sphere with g handles is the
orientable surface of *genus* g). The *genus* of a graph is the smallest g for which this
is possible. Finding it is hard in general, and exact formulas are known only for a few
families. For the complete bipartite graph $`K_{p,q}`$ Ringel proved in 1965 that the
genus is ⌈(p − 2)(q − 2)/4⌉.

Delete from $`K_{l,m,n}`$ all the edges between the two smaller parts. What is left is
the complete bipartite graph $`K_{l,m+n}`$, so the genus of $`K_{l,m,n}`$ is at least

```math
W(l,m,n)=\left\lceil\frac{(l-2)(m+n-2)}{4}\right\rceil .
```

White's conjecture says that this is always the answer: the m·n deleted edges can be put
back without adding a single handle. It was proved for many families of sizes over fifty
years (equal smaller parts, small cases, a large largest part, a part of size one in most
cases). The matching statement for nonorientable surfaces was settled by Ellingham, Stephens
and Zha in 2006, with three exceptions, and in 2017 and 2018 the same three announced a proof
of the orientable conjecture. As far as we found, that proof has not been published.

**What this page has.** A written proof of the conjecture for all sizes
([`PROOF.md`](PROOF.md)), and a proof in Lean of the same theorem, which follows the written
one in part and uses constructions of its own in the rest. Each stands without the other.

**Who did what.** The written proof was found by OpenAI's GPT-6.3 Astra on 11 and 12 December
2026, in five steps, working in the same project as the Claude sessions behind the other
results in this repository. After each step a Claude session read the new part line by line,
had the constructions rebuilt from the text and the embeddings verified by programs written
without sight of Astra's, and searched for earlier work. [`PROOF.md`](PROOF.md) is Astra's
text with the corrections of that review, which are listed at its end. The programs in
[`generator/`](generator/) are Astra's, unchanged. The Lean proof was written with Claude in
three stages, on 18, 19 and 22 December 2026; after each, a Claude session that wrote none of
it checked its statement. This page, the checkers and the separate write-up of one case in
[`both_odd/`](both_odd/) were made with Claude too.

## The statement as printed

White's thesis (A. T. White, *The genus of cartesian products of graphs*, Ph.D. thesis,
Michigan State University, 1969) could not be read here. The conjecture is quoted from
three later papers, which agree.

M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite
graphs", J. Combin. Theory Ser. B 96 (2006), read in the authors' preprint of 6 October
2003, where it is attributed to White:

> **Conjecture 1.** The orientable genus of $`K_{l,m,n}`$, where $`l \ge m \ge n`$, is
> $`g(K_{l,m,n}) = \lceil (l-2)(m+n-2)/4\rceil`$.

V. Kurauskas, "On the genus of the complete tripartite graph $`K_{n,n,1}`$",
Discrete Math. 340 (2017), [arXiv:1612.07888](https://arxiv.org/abs/1612.07888), in the
introduction:

> White [17] conjectured in 1965 that the genus of a complete tripartite graph
> $`K_{n,r,s}`$ with $`n\ge r\ge s`$, satisfies
> $`g(K_{n,r,s}) = L(n,r+s) = \lceil (n-2)(r+s-2)/4\rceil`$.

P. Pulgam and N. Malavadkar, [arXiv:2611.32318](https://arxiv.org/abs/2611.32318)
(November 2026), Problem 9.3:

> White's conjecture states that $`\gamma(K_{l,m,n})=\lceil(l-2)(m+n-2)/4\rceil`$ for
> $`l\ge m\ge n`$.

The definitions, in other words than the papers'. $`K_{l,m,n}`$ is the graph described in
the overview; the three sizes are positive integers. The *orientable genus* of a
connected graph is the least g such that the graph can be drawn without crossings on the
closed orientable surface of genus g.

## What is proved

**Theorem.** Let l ≥ m ≥ n ≥ 1 be integers. Then the orientable genus of $`K_{l,m,n}`$ is
⌈(l − 2)(m + n − 2)/4⌉.

Reading choices:

- **The range.** None of the three sources gives a lower limit for the sizes; a complete
  tripartite graph has three nonempty parts, so the conjecture is read for
  l ≥ m ≥ n ≥ 1, and the theorem covers all of that range.
- **Genus.** Orientable genus, as defined above. Both proofs work with *rotation systems* (a
  cyclic order of the neighbours at every vertex), which describe exactly the drawings of a
  connected graph on orientable surfaces in which every face is a disc; a drawing of smallest
  genus is always of this kind. This is a textbook theorem (Heffter, Edmonds, Youngs). It is
  the one step between `Claim` and the genus of the graph that is not in Lean, because Mathlib
  has no drawings of graphs on surfaces.

**What the proofs take from the literature.** The Lean proof takes nothing. The written proof
uses four statements, listed with their sources at the end of `PROOF.md`: the theorem on
rotation systems; Ringel's theorem; the "diamond sum", a standard way to glue two drawings,
whose short proof is included; and, only when the smallest part has one vertex and the middle
part is even, a theorem of Kurauskas (2017) that gives the drawing of $`K_{m,m,1}`$. All four
are refereed; the last was read in its arXiv version.

**Not part of the claim.** `PROOF.md` states one consequence at the end of its section 7,
a genus formula for certain products of graphs. It rests on a reduction in a preprint of
November 2026 that is not refereed and was not reviewed here.

## Idea of the proof

The full argument on paper is in [`PROOF.md`](PROOF.md). Here is its shape; what the Lean
proof does otherwise is said at the end. Call the two smaller
parts B (size m) and C (size n), and put s = m + n.

**Rows and squares.** In a drawing, the edges at a vertex of the largest part leave it in
some cyclic order, so that vertex gives a cyclic list of the s vertices of B ∪ C. Call
these lists *rows*. Conversely, take l rows and suppose every two neighbours u, v in a
row (in this order) are matched with two neighbours v, u in another row. Each matched
pair spans a square: row, u, other row, v. The squares glue to a closed surface carrying
$`K_{l,s}`$, provided that around each vertex of B ∪ C they form one fan and not several;
the proof calls this "the link is a single cycle". Counting faces, the genus is exactly
(l − 2)(s − 2)/4. The missing edges between B and C are then drawn as diagonals of
squares, at no cost, as long as every pair b, c sits at opposite corners of some square.
So the problem becomes: find l cyclic lists with a matching of this kind.

**Where the rounding goes.** The number (l − 2)(s − 2)/4 is an integer, a half-integer or
a quarter-integer, and White's formula rounds it up. The proof spends exactly that room:
a vertex whose squares form two fans in place of one costs half a handle to repair, and
one face with six sides in place of four costs a quarter. Each construction below allows
itself as many of these as the rounding gives, and no more.

**m rows by translation.** Take B = ℤ/m and one list of all residues that climbs by one,
jumps, and comes down by one. The m rows are its translates. The n vertices of C
("marks") are inserted at n places of the list, at the same places in every row; this
produces every b, c square at once. At the unmarked places a step b → b + 1 in one row
is matched with a step b + 1 → b in another. The fans at a residue are then described by
one permutation, the same for every residue, and its cycles can be read off. Where it
has too many cycles, the partners of two steps are exchanged along a matching of the
residues, which joins the cycles.

**More rows.** Gluing a drawing to Ringel's drawing of a complete bipartite graph along
one vertex of each (the diamond sum) adds rows and exactly the right number of handles,
as long as nothing is lost to rounding. So it is enough to build the drawings for l = m
and for the next few values of l, up to the first l at which (l − 2)(s − 2)/4 is an
integer. Passing from one l to the next is the delicate part: a few rows are cut and
reassembled into more rows, every old square is kept, and the bookkeeping shows that the
defect allowed at the smaller l is repaired at the larger.

**The cases.** What the list and the repairs look like depends on m and n modulo 4.

- *m and n both odd* (sections 2 to 6 of `PROOF.md`). One list, one exchange of
  partners, and a cut-and-reassemble step from l = m to l = m + 1. An independent
  write-up of this case, with its own programs, is in [`both_odd/`](both_odd/).
- *m even and n odd* (sections 7 and 8). The same kind of list, now with two steps of
  size two and a half-turn. A part of size one is handled by reduction to n = 3 and,
  for even m, starts from Kurauskas's drawing of $`K_{m,m,1}`$.
- *m odd and n even* (sections 9 to 11). Here quarter-handles appear. The rows are no
  longer translates of one list: near a few places they follow a table that repeats
  with period two along the rows. The proof checks the table on finitely many windows
  of rows and passes to all m by showing that removing four rows of the repeating part
  gives the same system for m − 4. For the 28 smallest sizes, where the tables do not
  fit, complete drawings are stored in a file and verified.
- *m and n both even* (section 12). A direct construction of twenty lines: the list
  (0, 1, …, h − 1, 2h − 1, …, h) with m = 2h, and one exchange of partners when
  (m − n − 2)/2 is odd. Here l = m needs no rounding at all.

**In Lean.** The Lean proof uses the same picture: rows, squares, diagonals, the diamond sum,
and the least loss that the rounding allows. For m odd and n even it does not take the tables
of `PROOF.md`. It uses tables of its own, in which the rows are translates of one another
except inside a short window, and the special rows inside the window are listed. A computer
search found them. Lean checks finitely many conditions on each table, and one general theorem
([`Fold.lean`](Fold.lean)) turns them into the drawing for every large m in a class modulo 4
and every n that fits.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository
on 22 December 2026 (`tools/check_lean.sh white_genus --require-sandbox`), printed:

```
ACCEPTED  slug=white_genus  result : Claim  (Claim as defined in conjectures/white_genus/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5cb850ac51595db2   proof sha256: ec910e0e7c493ec9   files:Statement Orbits Lower Tight Diag Trans Extend AddRow Even SysAdd N1 Swap BaseList C2Base C2F4 C2F0 C2Small N1b TransPre OddKData OddKCyc Split OddKCert Repair OddK TransVar GapData GapCyc GapCert Seeds Gap BothOdd OrbSwap DSum RingelSeeds Ringel N1Even TransSplit NatTrans HalfOne HalfThree Sec7 Repair2 NatSplit QuadPair QuadThree QuadOne QuadTop Sec8 DiagLocal SplitC DiagHex Repair3 Sec8Low BothEven RowOp Colour DiagK Tab Stage TabStage Fold Strand FoldFace TabGood TablesA TablesB TablesC TablesD TablesK TablesL SeedsEven BigSeed SeedsBig19 SeedsBig23 OddEven TabE EndTab TablesM TablesN SeedsOne N1Rest Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed the same night in the repository where
the work was done; the Lean files here are copies of the files there, unchanged. (`REVIEW.md`
in the last line is the review file of that repository; what it found is summarised here.) The
output says that Lean's kernel accepts `result : Claim` with the three standard axioms only.
A second checker, nanoda, which shares no code with Lean's, accepted the same proof on the same
day (24,781 definitions and theorems re-checked). Whether `Claim` says what the conjecture says is a judgement made by reading
[`Statement.lean`](Statement.lean); see the check of the statement below and
[how results are checked](../../docs/verification.md).

**The statement** ([`Statement.lean`](Statement.lean), without its comments):

```lean
abbrev V (l m n : ℕ) : Type := Fin l ⊕ Fin m ⊕ Fin n

def part {l m n : ℕ} : V l m n → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

structure Rot (l m n : ℕ) where
  rot : V l m n → V l m n → V l m n
  nbr : ∀ v u, part u ≠ part v → part (rot v u) ≠ part v
  cyc : ∀ v u w, part u ≠ part v → part w ≠ part v → ∃ i : ℕ, (rot v)^[i] u = w

abbrev Dart (l m n : ℕ) : Type := {d : V l m n × V l m n // part d.1 ≠ part d.2}

def Rot.next {l m n : ℕ} (R : Rot l m n) (d : Dart l m n) : Dart l m n :=
  ⟨(d.1.2, R.rot d.1.2 d.1.1), fun h => R.nbr d.1.2 d.1.1 d.2 h.symm⟩

noncomputable def Rot.faces {l m n : ℕ} (R : Rot l m n) : ℕ :=
  (Finset.univ.image (fun d : Dart l m n =>
    Finset.univ.filter (fun e : Dart l m n => ∃ i : ℕ, R.next^[i] d = e))).card

def W (l m n : ℕ) : ℕ := ((l - 2) * (m + n - 2) + 3) / 4

def Claim : Prop :=
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l → ∀ R : WhiteGenus.Rot l m n,
    (l + m + n) + R.faces + 2 * WhiteGenus.W l m n ≤ (l * m + l * n + m * n) + 2) ∧
  (∀ l m n : ℕ, 1 ≤ n → n ≤ m → m ≤ l →
    ∃ R : WhiteGenus.Rot l m n,
      (l + m + n) + R.faces + 2 * WhiteGenus.W l m n = (l * m + l * n + m * n) + 2)
```

`V l m n` are the vertices of $`K_{l,m,n}`$ and `part` says which part each lies in;
two vertices are joined exactly when their parts differ. In a `Rot`, `rot v u` is the
neighbour that follows u around v (`nbr`: neighbours go to neighbours; `cyc`: the neighbours
of v form one single cycle). A dart is an edge with a direction, `Rot.next` is the usual
face-tracing rule (after the dart from u to v comes the dart from v to the neighbour after u
around v), and `Rot.faces` counts its orbits, which are the faces. The genus g of the
drawing is then given by Euler's formula V − E + F = 2 − 2g, with V = l + m + n vertices and
E = lm + ln + mn edges; `Claim` writes it as V + F + 2g = E + 2. `W l m n` is White's number
⌈(l − 2)(m + n − 2)/4⌉, computed with natural numbers. `Claim` says that for all
l ≥ m ≥ n ≥ 1

1. every rotation system has genus at least W(l, m, n): the lower bound;
2. some rotation system has genus exactly W(l, m, n).

**Check of the statement.** Claude sessions that wrote none of the Lean files compared
`Statement.lean` with the conjecture as printed, on 18 and 19 December 2026 for the first two
stages and on 22 December 2026 for the statement above. To test the reading, they and the
session that wrote the last stage proved in Lean, from `Statement.lean` alone
([`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt),
[`checkers/statement_checks_2.lean.txt`](checkers/statement_checks_2.lean.txt)):

- `W` is the ceiling ⌈(l − 2)(m + n − 2)/4⌉ for all l ≥ m ≥ n ≥ 1;
- every choice of one cyclic order of the neighbours at every vertex is a `Rot`, and nothing
  else is, up to values of `rot` that play no role;
- face tracing is a permutation of the darts, and the sets that `Rot.faces` counts are exactly
  its cycles;
- `Claim` gives the conjecture in one line, with the ceiling taken in ℚ and Euler's formula in
  ℤ, and it gives the known small cases: a triangle ($`K_{1,1,1}`$) and $`K_{l,1,1}`$ are
  planar, $`K_{3,3,3}`$ has genus 1.

A separate program, [`checkers/all_rotations.cpp`](checkers/all_rotations.cpp), goes through
**every** rotation system of the eleven smallest graphs with the same definitions (71,663,616
for $`K_{3,2,2}`$). The least genus is White's number each time
([output](checkers/output/all_rotations.txt)).

**How the Lean proof is organised.** Eighty-three files, 29,086 lines. Most of it is ordinary
reasoning for all sizes. The Lean kernel does the finite computations: it checks the tables,
and traces the faces of the starting drawings that are given as explicit lists.

| File | What it does |
|---|---|
| [`Statement.lean`](Statement.lean) | the definitions and `Claim` |
| [`Orbits.lean`](Orbits.lean), [`Lower.lean`](Lower.lean) | the lower bound, from scratch: a weight on the darts shows 2F ≤ l(m + n) + 2mn, and V + E + F is even (face tracing is the product of two permutations), which gives the rounding |
| [`Tight.lean`](Tight.lean) | a drawing whose faces are triangles through the three parts and quadrangles of one kind (with one exceptional octagon when the count is 2 mod 4) has genus exactly W |
| [`Extend.lean`](Extend.lean), [`AddRow.lean`](AddRow.lean), [`OrbSwap.lean`](OrbSwap.lean), [`DSum.lean`](DSum.lean) | adding vertices to the largest part: two at a time, one at a time by a local rule, and the diamond sum of any two drawings with the count of faces |
| [`RingelSeeds.lean`](RingelSeeds.lean), [`Ringel.lean`](Ringel.lean) | Ringel's formula for $`K_{p,s}`$ (p, s ≥ 3) as an upper bound, by diamond sums from seven small drawings that the kernel traces |
| [`Diag.lean`](Diag.lean), [`DiagK.lean`](DiagK.lean), [`Trans.lean`](Trans.lean), [`TransPre.lean`](TransPre.lean), [`TransVar.lean`](TransVar.lean), [`NatTrans.lean`](NatTrans.lean) | row systems (drawings of $`K_{l,m+n}`$ given by rows), the diagonals that add the edges between the two smaller parts, and translated systems |
| [`Even.lean`](Even.lean), [`OddKData.lean`](OddKData.lean), [`OddKCyc.lean`](OddKCyc.lean), [`OddKCert.lean`](OddKCert.lean), [`Split.lean`](Split.lean), [`Repair.lean`](Repair.lean), [`OddK.lean`](OddK.lean), [`GapData.lean`](GapData.lean), [`GapCyc.lean`](GapCyc.lean), [`GapCert.lean`](GapCert.lean), [`Seeds.lean`](Seeds.lean), [`Gap.lean`](Gap.lean), [`BothOdd.lean`](BothOdd.lean) | m and n both odd (sections 2 to 5 of the written proof) |
| [`SysAdd.lean`](SysAdd.lean), [`N1.lean`](N1.lean), [`BaseList.lean`](BaseList.lean), [`C2Base.lean`](C2Base.lean), [`C2F4.lean`](C2F4.lean), [`C2F0.lean`](C2F0.lean), [`C2Small.lean`](C2Small.lean), [`Swap.lean`](Swap.lean), [`N1b.lean`](N1b.lean) | n = 1 with m odd |
| [`TransSplit.lean`](TransSplit.lean), [`NatSplit.lean`](NatSplit.lean), [`HalfThree.lean`](HalfThree.lean), [`HalfOne.lean`](HalfOne.lean), [`Sec7.lean`](Sec7.lean), [`QuadPair.lean`](QuadPair.lean), [`QuadThree.lean`](QuadThree.lean), [`QuadOne.lean`](QuadOne.lean), [`QuadTop.lean`](QuadTop.lean), [`Repair2.lean`](Repair2.lean), [`Sec8.lean`](Sec8.lean), [`DiagLocal.lean`](DiagLocal.lean), [`SplitC.lean`](SplitC.lean), [`DiagHex.lean`](DiagHex.lean), [`Repair3.lean`](Repair3.lean), [`Sec8Low.lean`](Sec8Low.lean) | m even and n ≥ 3 odd (sections 7 and 8) |
| [`BothEven.lean`](BothEven.lean) | m and n both even (section 12) |
| [`RowOp.lean`](RowOp.lean), [`Colour.lean`](Colour.lean) | one more row that uses up a long face |
| [`Tab.lean`](Tab.lean), [`Stage.lean`](Stage.lean), [`TabStage.lean`](TabStage.lean), [`Fold.lean`](Fold.lean), [`Strand.lean`](Strand.lean), [`FoldFace.lean`](FoldFace.lean), [`TabGood.lean`](TabGood.lean), [`TabE.lean`](TabE.lean), [`EndTab.lean`](EndTab.lean) | the general theorem on tables: finitely many conditions on one table give the drawing for every large m in a class modulo 4 |
| [`TablesA.lean`](TablesA.lean), [`TablesB.lean`](TablesB.lean), [`TablesC.lean`](TablesC.lean), [`TablesD.lean`](TablesD.lean), [`TablesK.lean`](TablesK.lean), [`TablesL.lean`](TablesL.lean), [`SeedsEven.lean`](SeedsEven.lean), [`BigSeed.lean`](BigSeed.lean), [`SeedsBig19.lean`](SeedsBig19.lean), [`SeedsBig23.lean`](SeedsBig23.lean), [`OddEven.lean`](OddEven.lean) | m odd and n even (in place of sections 9 to 11): the tables, thirteen small drawings and nine for m = 19 and 23, and every l ≥ m from them |
| [`N1Even.lean`](N1Even.lean), [`TablesM.lean`](TablesM.lean), [`TablesN.lean`](TablesN.lean), [`SeedsOne.lean`](SeedsOne.lean), [`N1Rest.lean`](N1Rest.lean) | n = 1 with m even |
| [`Proof.lean`](Proof.lean) | everything together: `theorem result : Claim` |

Where the Lean proof differs from the written one:

- **The lower bound** is proved by counting faces, without Ringel's theorem, and the drawings
  of complete bipartite graphs that the diamond sum needs are built, not cited.
- **m odd and n even.** Other tables, as described [above](#idea-of-the-proof), found with a
  constraint solver on 21 and 22 December 2026. Nothing rests on the solver: the tables are in
  the Lean files. Twenty-two single drawings come from Astra's programs: thirteen with m ≤ 7
  and nine with m = 19 or 23.
- **n = 1.** The written proof gets these from n = 3 and, for even m, from Kurauskas's theorem.
  The Lean proof uses neither: it has its own lists and tables, and three small drawings
  ($`K_{6,6,1}`$, $`K_{6,4,1}`$, $`K_{10,8,1}`$) printed by Astra's programs.
- **m even and n odd.** For m ≡ 2 (mod 4), and for 4 ∣ m with n ≡ 1 (mod 4), other lists of the
  same kind, chosen so that no exchange of partners is needed.

### Review of the written proof

`PROOF.md` was reviewed on 11 and 12 December 2026, before any of it was in Lean:

1. **Read line by line** by a Claude session that had not written it, in four rounds as the
   proof grew. It found no hole; the corrections it asked for were matters of wording, and are
   listed at the end of `PROOF.md`.
2. **Rebuilt from the text** six times, once for each group of sections, by programs written
   without Astra's: for example all 436 pairs of odd numbers 3 ≤ n ≤ m ≤ 61 with
   (m − n)/2 ≠ 1, and all 465 pairs of even numbers n ≤ m ≤ 60. Every claim held in every case
   tried.
3. **The drawings verified** by two programs that share no code (one in Python, one in C): they
   check that the graph is exactly $`K_{l,m,n}`$, trace the faces and compute the genus. The
   saved runs cover every triple with n ≤ m ≤ 12 and l ≤ m + n + 3 and 100 random larger ones
   ([776 embeddings](checkers/output/run_checks.txt)), and every triple with n ≤ m ≤ 24 and 300
   random larger ones ([4,100 embeddings](checkers/output/run_checks_large.txt)); none failed.

To run the programs (Python 3, no packages needed; a C compiler is used if present):

```bash
cd conjectures/white_genus/generator
python3 rotations.py 10 9 4 > k.json      # one embedding, here of K_{10,9,4}
python3 rotations.py --test 45            # every n <= m <= 45 with l = m .. m+4
python3 verify.py                         # the steps of the proof on small cases
cd ../checkers
python3 run_checks.py                     # two independent checkers, under a minute
```

## Is it new?

**No. M. N. Ellingham, D. C. Stephens and X. Zha announced a proof of the whole conjecture in
2017 and 2018.** What we found, on 22 December 2026:

- V. Kurauskas and U. Šiurienė, "Symmetric road interchanges",
  [arXiv:1801.03860](https://arxiv.org/abs/1801.03860) (January 2018), page 1: "the complete
  proof of the conjecture has been announced very recently by Ellingham, Stephens and Zha".
  Their reference is "The orientable genus of complete tripartite graphs, announced in Joint
  Mathematics Meetings San Diego 2018".
- The abstracts of two talks by the three at meetings of the American Mathematical Society,
  1133-05-185 (autumn 2017) and 1135-05-372 (January 2018, marked "Preliminary report"). The
  Society's site refuses the machines used here, so we saw only the extracts that a search
  engine shows. The second says that the proof goes through sixteen cases, by m and n modulo 4.

**No published proof was found**: not on arXiv, in zbMATH Open or in OpenAlex, not on
Ellingham's publication page, and not in a general web search, all on 22 December 2026. Wan's
survey of 2023 and Pulgam and Malavadkar (November 2026) still give the conjecture as open. So
the three very probably settled it eight years before this page, and the proofs here may be the
first that anyone can read or run. If you know of a written version of theirs, please
[tell us](https://github.com/marcosmartinsalvador/conjecture-proofs/issues) and it will be
cited here.

**In print before, with proofs.**

- *m + n even and l ≥ m + n.* M. N. Ellingham and C. Stephens, "The orientable genus of
  some joins of complete graphs with large edgeless graphs", Discrete Math. 309 (2009)
  1190–1198, Corollary 3.2: if G is a simple graph on an even number k of vertices and
  l ≥ k, then the graph obtained from G by adding l new vertices joined to all of G has
  the genus of $`K_{l,k}`$. With G = $`K_{m,n}`$ this is White's formula for every
  l ≥ m + n. Read in the authors' preprint.
- *Families of pairs (m, n).* m = n; and for even m, n = m − 2 and n = m/2 (Stahl and
  White, 1976; Craft, 1991; Kawarabayashi, Stephens and Zha, 2004; Shao and Liu, 2010),
  as reported in Wan's survey and in the preprint of Ellingham, Stephens and Zha.
- *A part of size one.* $`K_{m,m,1}`$ for even m (Kurauskas, 2017) and for odd m (Lv and
  Chen, 2019); with the first item and Kurauskas's remarks this gives all of n = 1 for
  odd m and for m ≡ 2 (mod 4), and part of it when 4 divides m.
- *Special values of m + n.* When m + n is 2^p + 1 or 2^p + 2, or in one of two related
  families (27, 51, 77, 78, …), the formula is in print for l from about m + n on
  (Ellingham and Stephens 2009, Corollary 4.6; M. N. Ellingham and J. Z. Schroeder,
  J. Graph Theory 77 (2014), Corollaries 5.7 and 5.9; read in the authors' preprints).
- *Small or large cases.* m + n ≤ 6 (White); l ≤ 5 (Ellingham, Stephens and Zha, 2005);
  l large compared with m + n (Craft, known here only from later papers); genus at most
  2 (H. Su and G. Tang, Discrete Math. Algorithms Appl. 18 (2026), read by its abstract).

For the other sizes, which are most of the range m ≤ l < m + n and, when m + n is odd, most of
the range above it too, we found no proof in print. The smallest are $`K_{6,5,2}`$,
$`K_{6,6,2}`$, $`K_{6,4,3}`$ and $`K_{6,5,3}`$.

**Earlier announcements.** Ellingham, Stephens and Zha wrote in 2003, in the preprint of their
paper on the nonorientable genus, that they could prove the orientable conjecture in eight of
the sixteen classes of (m, n) modulo 4, and a preprint of Ellingham and Stephens of September
2004 widened that list.

**A citation that looks wrong.** Three texts (Kurauskas 2017; Wan's survey, 2023; Pulgam
and Malavadkar, 2026) say that White's conjecture was confirmed for three even parts by
Hartsfield and Ringel in 1990. We could not read that paper. Its title and its review in
zbMATH are about drawings in which every face has four sides, and for a complete
tripartite graph such a drawing has genus W + mn/4, which is more than White's formula
allows; and the list of proved cases in Ellingham, Stephens and Zha (2006, read in the
preprint of 2003) does not contain it. So we do not count three even parts as proved there.

**Computed cases.** A table of the genus of 3,663 complete tripartite graphs, each
computed separately by a search program, was posted on
[A. Ulrigg's website](https://austinulrigg.com) on 9 and 10 December 2026, all agreeing with
White's formula. It gives no general construction.

**What could not be read.** Several hosts refuse the machines used here, so these texts
were seen only through abstracts, reviews and later papers that describe them: the two
abstracts above; Kawarabayashi, Stephens and Zha, "Orientable and nonorientable genera for some
complete tripartite graphs", SIAM J. Discrete Math. 18 (2004); Craft's thesis (1991) and paper
(1998) on the genus of joins; Stahl and White (1976); Hartsfield and Ringel's paper of
1990; White's thesis and book; the paper of Su and Tang (2026) beyond its abstract; and
the journal versions of the papers read in preprint.

## Files

| File | What it is |
|---|---|
| [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and eighty-one other `.lean` files | The Lean statement and proof of the whole theorem; the files are listed under [machine check](#machine-check) |
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text with the corrections of the review, which are listed at its end, together with the statements taken from the literature |
| [`generator/rotations.py`](generator/rotations.py) | Prints the embedding of $`K_{l,m,n}`$ that the written proof builds, for any l ≥ m ≥ n ≥ 1, as one cyclic list of neighbours per vertex. With `--test N` it builds and traces every case up to m = N |
| [`generator/oddstart.py`](generator/oddstart.py), [`generator/sparse.py`](generator/sparse.py), [`generator/extendall.py`](generator/extendall.py) | The parts of the construction for sections 9 to 11 and for the diamond sums. They contain the tables the written proof refers to |
| [`generator/seeds.json`](generator/seeds.json), [`generator/small_even.json`](generator/small_even.json) | The small embeddings the written proof uses as data: three for two odd parts, 28 for odd m with n = 2, 4, 6 |
| [`generator/verify.py`](generator/verify.py) | Tests the steps of the written proof on small cases |
| [`checkers/check_py.py`](checkers/check_py.py), [`checkers/check_c.c`](checkers/check_c.c), [`checkers/run_checks.py`](checkers/run_checks.py) | Two independent verifiers of an embedding, which share no code with each other or with the generator, and the program that runs both over a range of sizes; [`checkers/output/`](checkers/output/) holds the saved runs |
| [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt), [`checkers/statement_checks_2.lean.txt`](checkers/statement_checks_2.lean.txt), [`checkers/all_rotations.cpp`](checkers/all_rotations.cpp) | The tests of `Statement.lean` described under [machine check](#machine-check) |
| [`both_odd/`](both_odd/) | The first version of this page's proof: the case of two odd smaller parts, written out from scratch, with its own programs |
| [`lean_programs/base_lists.py`](lean_programs/base_lists.py), [`lean_programs/gap_model.py`](lean_programs/gap_model.py) | Two programs behind the Lean proof: the first re-checks the lists used for n = 1 with m odd, the second compares the Lean form of section 3 with the text's construction. Nothing in the Lean proof rests on them |
| `result.json` | The data behind this result's entry in the catalogue |
